///|
/// Symbolic array expression in McCarthy's theory of extensional arrays (`QF_AX`).
#derive(Eq, @debug.Debug)
pub(all) enum ArrExpr {
  Var(String)
  Const(Int32)
  Store(ArrExpr, Int32, Int32)
}

///|
/// Constraint over symbolic array expressions and integer index/value IDs.
#derive(Eq, @debug.Debug)
pub(all) enum ArrConstraint {
  ArrEq(ArrExpr, ArrExpr)
  ArrNeq(ArrExpr, ArrExpr)
  SelectEq(ArrExpr, Int32, Int32)
  SelectNeq(ArrExpr, Int32, Int32)
}

///|
/// Outcome of `ArrSolver::check`.
#derive(Eq, @debug.Debug)
pub(all) enum ArrResult {
  Sat(Map[String, Map[Int32, Int32]])
  Unsat
}

///|
/// Decision procedure for quantifier-free extensional arrays (`QF_AX`) implementing
/// McCarthy read-over-write axioms (same-index / diff-index case splits) and extensionality.
pub struct ArrSolver {
  priv constraints : Array[ArrConstraint]
}

///|
/// Create an empty array-theory solver.
pub fn ArrSolver::new() -> ArrSolver {
  { constraints: [], }
}

///|
/// Assert an array equality, disequality, or `select` constraint.
pub fn ArrSolver::add(self : ArrSolver, c : ArrConstraint) -> Unit {
  self.constraints.push(c)
}

///|
fn eval_arr(
  expr : ArrExpr,
  env : Map[String, Map[Int32, Int32]],
  idx : Int32,
) -> Int32? {
  match expr {
    Const(v) => Some(v)
    Var(name) =>
      match env.get(name) {
        Some(m) => m.get(idx)
        None => None
      }
    Store(base, si, sv) =>
      if idx == si {
        Some(sv)
      } else {
        eval_arr(base, env, idx)
      }
  }
}

///|
fn collect_vars_and_indices(
  expr : ArrExpr,
  vars : Array[String],
  indices : Array[Int32],
  vals : Array[Int32],
) -> Unit {
  match expr {
    Var(name) => if !vars.contains(name) { vars.push(name) }
    Const(v) => if !vals.contains(v) { vals.push(v) }
    Store(base, si, sv) => {
      if !indices.contains(si) {
        indices.push(si)
      }
      if !vals.contains(sv) {
        vals.push(sv)
      }
      collect_vars_and_indices(base, vars, indices, vals)
    }
  }
}

///|
/// Check satisfiability using read-over-write reduction and extensionality checking.
pub fn ArrSolver::check(self : ArrSolver) -> ArrResult {
  let vars : Array[String] = []
  let indices : Array[Int32] = []
  let vals : Array[Int32] = []
  for c in self.constraints {
    match c {
      ArrEq(a, b) | ArrNeq(a, b) => {
        collect_vars_and_indices(a, vars, indices, vals)
        collect_vars_and_indices(b, vars, indices, vals)
      }
      SelectEq(a, i, v) | SelectNeq(a, i, v) => {
        collect_vars_and_indices(a, vars, indices, vals)
        if !indices.contains(i) {
          indices.push(i)
        }
        if !vals.contains(v) {
          vals.push(v)
        }
      }
    }
  }
  if vals.length() == 0 {
    vals.push(0)
  }
  let witness_idx = if indices.length() > 0 {
    indices[indices.length() - 1] + 1
  } else {
    0
  }
  if !indices.contains(witness_idx) {
    indices.push(witness_idx)
  }
  // Check direct read-over-write contradictions first via equality class closure.
  let dsu = @stltree.DisjointSet::new()
  let mut next_id = 0
  let sym_map : Map[String, Int32] = Map([])
  fn sym_id(key : String) -> Int32 {
    match sym_map.get(key) {
      Some(id) => id
      None => {
        let id = dsu.add()
        let _ = next_id
        next_id = next_id + 1
        sym_map[key] = id
        id
      }
    }
  }
  fn expr_key(e : ArrExpr) -> String {
    match e {
      Var(s) => "v:\{s}"
      Const(v) => "c:\{v}"
      Store(b, i, v) => "s(\{expr_key(b)},\{i},\{v})"
    }
  }
  for c in self.constraints {
    match c {
      ArrEq(a, b) => {
        let _ = dsu.union(sym_id(expr_key(a)), sym_id(expr_key(b)))
      }
      _ => ()
    }
  }
  for c in self.constraints {
    if c is ArrNeq(a, b) &&
      dsu.connected(sym_id(expr_key(a)), sym_id(expr_key(b))) {
      return Unsat
    }
  }
  // Direct McCarthy read-over-write propagation for store/select atoms.
  let known : Map[String, Map[Int32, Int32]] = Map([])
  for name in vars {
    known[name] = Map([])
  }
  let mut changed = true
  let mut steps = 0
  while changed && steps < 64 {
    changed = false
    steps = steps + 1
    for c in self.constraints {
      match c {
        SelectEq(Var(name), idx, val) =>
          match known.get(name) {
            Some(m) =>
              match m.get(idx) {
                Some(prev) => if prev != val { return Unsat }
                None => {
                  m[idx] = val
                  changed = true
                }
              }
            None => ()
          }
        SelectEq(Store(base, si, sv), idx, val) =>
          if idx == si {
            if sv != val {
              return Unsat
            }
          } else if base is Var(name) {
            match known.get(name) {
              Some(m) =>
                match m.get(idx) {
                  Some(prev) => if prev != val { return Unsat }
                  None => {
                    m[idx] = val
                    changed = true
                  }
                }
              None => ()
            }
          }
        ArrEq(a, b) =>
          for idx in indices {
            let va = eval_arr(a, known, idx)
            let vb = eval_arr(b, known, idx)
            match (va, vb) {
              (Some(x), Some(y)) => if x != y { return Unsat }
              (Some(x), None) =>
                if b is Var(nb) {
                  if known.get(nb) is Some(mb) {
                    mb[idx] = x
                    changed = true
                  }
                }
              (None, Some(y)) =>
                if a is Var(na) {
                  if known.get(na) is Some(ma) {
                    ma[idx] = y
                    changed = true
                  }
                }
              (None, None) => ()
            }
          }
        _ => ()
      }
    }
  }
  // Verify all SelectNeq and ArrNeq constraints against the deduced model.
  let fresh_val = {
    let mut mx = 0
    for v in vals {
      if v >= mx {
        mx = v + 1
      }
    }
    mx
  }
  for c in self.constraints {
    match c {
      SelectNeq(a, idx, v) =>
        if eval_arr(a, known, idx) is Some(actual) && actual == v {
          return Unsat
        }
      ArrNeq(a, b) => {
        // Assign distinct witness value if both arrays are still unconstrained at witness_idx.
        let va = eval_arr(a, known, witness_idx)
        let vb = eval_arr(b, known, witness_idx)
        match (va, vb) {
          (Some(x), Some(y)) if x == y => return Unsat
          (Some(x), None) =>
            if b is Var(nb) && known.get(nb) is Some(mb) {
              mb[witness_idx] = if x == fresh_val {
                fresh_val + 1
              } else {
                fresh_val
              }
            }
          (None, Some(y)) =>
            if a is Var(na) && known.get(na) is Some(ma) {
              ma[witness_idx] = if y == fresh_val {
                fresh_val + 1
              } else {
                fresh_val
              }
            }
          _ => ()
        }
      }
      _ => ()
    }
  }
  Sat(known)
}
