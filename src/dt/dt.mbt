///|
/// Algebraic datatype term node (variable or constructor application).
#derive(Eq, @debug.Debug)
pub(all) enum DtTerm {
  Var(String)
  Ctor(name~ : String, args~ : Array[DtTerm])
}

///|
/// Outcome of `DtSolver::check`.
#derive(Eq, @debug.Debug)
pub(all) enum DtResult {
  Sat
  Unsat(reason~ : String)
}

///|
/// Decision procedure for algebraic datatypes (`QF_DT`) enforcing constructor injectivity,
/// constructor disjointness, and acyclicity (occurs-check).
pub struct DtSolver {
  priv eqs : Array[(DtTerm, DtTerm)]
  priv neqs : Array[(DtTerm, DtTerm)]
  priv testers : Array[(DtTerm, String, Bool)]
}

///|
/// Create an empty algebraic datatype solver.
pub fn DtSolver::new() -> DtSolver {
  { eqs: [], neqs: [], testers: [], }
}

///|
/// Assert equality between two datatype terms.
pub fn DtSolver::assert_eq(self : DtSolver, a : DtTerm, b : DtTerm) -> Unit {
  self.eqs.push((a, b))
}

///|
/// Assert disequality between two datatype terms.
pub fn DtSolver::assert_neq(self : DtSolver, a : DtTerm, b : DtTerm) -> Unit {
  self.neqs.push((a, b))
}

///|
/// Assert tester predicate `is_<ctor>(term)` (or its negation when `positive = false`).
pub fn DtSolver::assert_is(
  self : DtSolver,
  term : DtTerm,
  ctor_name : String,
  positive~ : Bool = true,
) -> Unit {
  self.testers.push((term, ctor_name, positive))
}

///|
fn term_key(t : DtTerm) -> String {
  match t {
    Var(s) => "v:\{s}"
    Ctor(name~, args~) => {
      let joined = args.map(term_key).join(",")
      "c:\{name}(\{joined})"
    }
  }
}

///|
fn occurs_in(
  target : String,
  term : DtTerm,
  env : Map[String, DtTerm],
  depth : Int32,
) -> Bool {
  if depth > 64 {
    return false
  }
  match term {
    Var(name) =>
      if name == target {
        true
      } else {
        match env.get(name) {
          Some(bound) => occurs_in(target, bound, env, depth + 1)
          None => false
        }
      }
    Ctor(args~, ..) => {
      for a in args {
        if occurs_in(target, a, env, depth + 1) {
          return true
        }
      }
      false
    }
  }
}

///|
fn unify(
  a : DtTerm,
  b : DtTerm,
  env : Map[String, DtTerm],
) -> Result[Unit, String] {
  let ra = match a {
    Var(n) =>
      match env.get(n) {
        Some(t) => t
        None => a
      }
    _ => a
  }
  let rb = match b {
    Var(n) =>
      match env.get(n) {
        Some(t) => t
        None => b
      }
    _ => b
  }
  if ra == rb {
    return Ok(())
  }
  match (ra, rb) {
    (Var(n), t) => {
      if occurs_in(n, t, env, 0) {
        return Err("acyclicity violation: \{n} occurs in constructor term")
      }
      env[n] = t
      Ok(())
    }
    (t, Var(n)) => {
      if occurs_in(n, t, env, 0) {
        return Err("acyclicity violation: \{n} occurs in constructor term")
      }
      env[n] = t
      Ok(())
    }
    (Ctor(name=n1, args=a1), Ctor(name=n2, args=a2)) => {
      if n1 != n2 || a1.length() != a2.length() {
        return Err("constructor clash: \{n1} vs \{n2}")
      }
      for i = 0; i < a1.length(); i = i + 1 {
        match unify(a1[i], a2[i], env) {
          Ok(_) => ()
          Err(e) => return Err(e)
        }
      }
      Ok(())
    }
  }
}

///|
fn resolve_term(t : DtTerm, env : Map[String, DtTerm], depth : Int32) -> DtTerm {
  if depth > 64 {
    return t
  }
  match t {
    Var(n) =>
      match env.get(n) {
        Some(bound) => resolve_term(bound, env, depth + 1)
        None => t
      }
    Ctor(name~, args~) =>
      Ctor(name~, args=args.map(a => resolve_term(a, env, depth + 1)))
  }
}

///|
/// Check satisfiability of asserted datatype equalities, disequalities, and testers.
pub fn DtSolver::check(self : DtSolver) -> DtResult {
  let env : Map[String, DtTerm] = Map([])
  let dsu = @stltree.DisjointSet::new()
  let ids : Map[String, Int32] = Map([])
  fn id_of(t : DtTerm) -> Int32 {
    let k = term_key(t)
    match ids.get(k) {
      Some(i) => i
      None => {
        let i = dsu.add()
        ids[k] = i
        i
      }
    }
  }
  for pair in self.eqs {
    let _ = dsu.union(id_of(pair.0), id_of(pair.1))
    match unify(pair.0, pair.1, env) {
      Ok(_) => ()
      Err(reason) => return Unsat(reason~)
    }
  }
  for pair in self.neqs {
    let ra = resolve_term(pair.0, env, 0)
    let rb = resolve_term(pair.1, env, 0)
    if ra == rb {
      return Unsat(reason="disequality violated after unification")
    }
  }
  for t in self.testers {
    let (term, cname, positive) = t
    let rt = resolve_term(term, env, 0)
    if rt is Ctor(name=actual, ..) {
      let matches = actual == cname
      if matches != positive {
        return Unsat(reason="tester mismatch on \{actual} vs \{cname}")
      }
    }
  }
  Sat
}
