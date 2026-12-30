///|
/// Optimization direction for an OMT linear integer objective.
#derive(Eq, @debug.Debug)
pub(all) enum OptDir {
  Minimize
  Maximize
}

///|
/// Multi-objective combination strategy for `OmtSolver`.
#derive(Eq, @debug.Debug)
pub(all) enum OmtMode {
  Single
  Lexicographic
  Pareto
  Box
}

///|
/// Linear integer objective `sum(a_i * x_i)`.
pub(all) struct Objective {
  dir : OptDir
  terms : Array[(String, @bigint.BigInt)]
}

///|
/// Result of solving an OMT problem.
pub(all) enum OmtResult {
  Optimal(value~ : @bigint.BigInt, model~ : Map[String, @bigint.BigInt])
  Unsat
  Unbounded
}

///|
fn eval_obj(
  obj : Objective,
  model : Map[String, @bigint.BigInt],
) -> @bigint.BigInt {
  let zero = @bigint.BigInt::from_int(0)
  let mut acc = zero
  for pair in obj.terms {
    acc = acc + pair.1 * model.get(pair.0).unwrap_or(zero)
  }
  acc
}

///|
fn tighten_constraint(
  obj : Objective,
  best_val : @bigint.BigInt,
  strict : Bool,
) -> @lia.IntConstraint {
  let one = @bigint.BigInt::from_int(1)
  match obj.dir {
    Minimize =>
      { terms: obj.terms, rhs: if strict { best_val - one } else { best_val }, }
    Maximize =>
      {
        terms: obj.terms.map(p => (p.0, -p.1)),
        rhs: if strict {
          -(best_val + one)
        } else {
          -best_val
        },
      }
  }
}

///|
/// Optimization Modulo Theories (OMT) solver over exact integer linear arithmetic (`@lia.LiaSolver`).
struct OmtSolver {
  constraints : Array[@lia.IntConstraint]
  objectives : Array[Objective]
}

///|
/// Create an empty `OmtSolver`.
pub fn OmtSolver::new() -> OmtSolver {
  { constraints: [], objectives: [], }
}

///|
/// Add an integer inequality `sum(a_i * x_i) <= rhs`.
pub fn OmtSolver::add_le(
  self : OmtSolver,
  terms : Array[(String, @bigint.BigInt)],
  rhs : @bigint.BigInt,
) -> Unit {
  self.constraints.push({ terms, rhs, })
}

///|
/// Add a linear optimization objective.
pub fn OmtSolver::add_objective(self : OmtSolver, obj : Objective) -> Unit {
  self.objectives.push(obj)
}

///|
fn OmtSolver::solve_with_extra(
  self : OmtSolver,
  extra : Array[@lia.IntConstraint],
) -> Map[String, @bigint.BigInt]? {
  let s = @lia.LiaSolver::new()
  for c in self.constraints {
    s.add_le(c.terms, c.rhs)
  }
  for c in extra {
    s.add_le(c.terms, c.rhs)
  }
  s.check()
}

///|
fn OmtSolver::optimize_one(
  self : OmtSolver,
  obj : Objective,
  base_extra : Array[@lia.IntConstraint],
  max_iters : Int32,
) -> (@bigint.BigInt, Map[String, @bigint.BigInt])? {
  guard self.solve_with_extra(base_extra) is Some(init_model) else {
    return None
  }
  let mut best_model = init_model
  let mut best_val = eval_obj(obj, best_model)
  for _iter = 0; _iter < max_iters; _iter = _iter + 1 {
    let extra = base_extra.copy()
    extra.push(tighten_constraint(obj, best_val, true))
    match self.solve_with_extra(extra) {
      Some(m) => {
        best_model = m
        best_val = eval_obj(obj, m)
      }
      None => return Some((best_val, best_model))
    }
  }
  Some((best_val, best_model))
}

///|
/// Optimize registered objectives using the selected `OmtMode` strategy.
pub fn OmtSolver::solve(
  self : OmtSolver,
  mode~ : OmtMode = Single,
  max_iters~ : Int32 = 128,
) -> OmtResult {
  if self.objectives.length() == 0 {
    return Unsat
  }
  match mode {
    Single =>
      match self.optimize_one(self.objectives[0], [], max_iters) {
        Some((v, m)) => Optimal(value=v, model=m)
        None => Unsat
      }
    Lexicographic => {
      let fixed : Array[@lia.IntConstraint] = []
      let mut last_val = @bigint.BigInt::from_int(0)
      let mut last_model : Map[String, @bigint.BigInt] = Map([])
      for i = 0; i < self.objectives.length(); i = i + 1 {
        let obj = self.objectives[i]
        guard self.optimize_one(obj, fixed, max_iters) is Some((v, m)) else {
          return Unsat
        }
        if i == 0 {
          last_val = v
        }
        last_model = m
        fixed.push(tighten_constraint(obj, v, false))
      }
      Optimal(value=last_val, model=last_model)
    }
    Box => {
      let box_vals = self.solve_box(max_iters~)
      if box_vals.length() == 0 {
        Unsat
      } else {
        Optimal(value=box_vals[0].0, model=box_vals[0].1)
      }
    }
    Pareto => {
      let front = self.solve_pareto(max_iters~)
      if front.length() == 0 {
        Unsat
      } else {
        Optimal(value=front[0].0[0], model=front[0].1)
      }
    }
  }
}

///|
/// Independently optimize each objective (Box multi-objective mode).
pub fn OmtSolver::solve_box(
  self : OmtSolver,
  max_iters~ : Int32 = 128,
) -> Array[(@bigint.BigInt, Map[String, @bigint.BigInt])] {
  let out : Array[(@bigint.BigInt, Map[String, @bigint.BigInt])] = []
  for obj in self.objectives {
    if self.optimize_one(obj, [], max_iters) is Some(ans) {
      out.push(ans)
    }
  }
  out
}

///|
/// Compute non-dominated Pareto-optimal points across registered objectives.
pub fn OmtSolver::solve_pareto(
  self : OmtSolver,
  max_iters~ : Int32 = 64,
  max_points~ : Int32 = 8,
) -> Array[(Array[@bigint.BigInt], Map[String, @bigint.BigInt])] {
  if self.objectives.length() == 0 {
    return []
  }
  let front : Array[(Array[@bigint.BigInt], Map[String, @bigint.BigInt])] = []
  let cuts : Array[@lia.IntConstraint] = []
  for _p = 0; _p < max_points; _p = _p + 1 {
    guard self.optimize_one(self.objectives[0], cuts, max_iters) is Some((_, m)) else {
      break
    }
    let vals = self.objectives.map(o => eval_obj(o, m))
    front.push((vals, m))
    // Require strict improvement on at least the last objective for the next point.
    let last_idx = self.objectives.length() - 1
    cuts.push(
      tighten_constraint(self.objectives[last_idx], vals[last_idx], true),
    )
  }
  front
}

///|
/// Count distinct integer models within an explicit axis-aligned box `[lo, hi]` for each variable.
pub fn count_models(
  constraints : Array[@lia.IntConstraint],
  vars : Array[(String, Int32, Int32)],
) -> Int64 {
  let env : Map[String, @bigint.BigInt] = Map([])
  let mut count = 0L
  fn go(idx : Int32) -> Unit {
    if idx == vars.length() {
      let zero = @bigint.BigInt::from_int(0)
      for c in constraints {
        let mut lhs = zero
        for p in c.terms {
          lhs = lhs + p.1 * env.get(p.0).unwrap_or(zero)
        }
        if lhs > c.rhs {
          return
        }
      }
      count = count + 1L
      return
    }
    let (name, lo, hi) = vars[idx]
    for v = lo; v <= hi; v = v + 1 {
      env[name] = @bigint.BigInt::from_int(v)
      go(idx + 1)
    }
  }
  go(0)
  count
}
