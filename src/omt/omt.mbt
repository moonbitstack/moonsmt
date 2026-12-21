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
/// Optimization Modulo Theories (OMT) solver over exact integer linear arithmetic (`@lia.LiaSolver`).
pub struct OmtSolver {
  priv constraints : Array[@lia.IntConstraint]
  priv objectives : Array[Objective]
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
/// Optimize the first registered objective using iterative bound tightening over `LiaSolver`.
pub fn OmtSolver::solve(
  self : OmtSolver,
  mode~ : OmtMode = Single,
  max_iters~ : Int32 = 128,
) -> OmtResult {
  let _ = mode
  if self.objectives.length() == 0 {
    return Unsat
  }
  let obj = self.objectives[0]
  let one = @bigint.BigInt::from_int(1)
  guard self.solve_with_extra([]) is Some(init_model) else { return Unsat }
  let mut best_model = init_model
  let mut best_val = eval_obj(obj, best_model)
  for _iter = 0; _iter < max_iters; _iter = _iter + 1 {
    let extra : Array[@lia.IntConstraint] = match obj.dir {
      Minimize => [{ terms: obj.terms, rhs: best_val - one, }]
      Maximize =>
        [{ terms: obj.terms.map(p => (p.0, -p.1)), rhs: -(best_val + one), }]
    }
    match self.solve_with_extra(extra) {
      Some(m) => {
        best_model = m
        best_val = eval_obj(obj, m)
      }
      None => return Optimal(value=best_val, model=best_model)
    }
  }
  Optimal(value=best_val, model=best_model)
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
