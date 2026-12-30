///|
/// Linear integer constraint `sum(a_i * x_i) <= rhs` (with integer coefficients and rhs).
pub(all) struct IntConstraint {
  terms : Array[(String, @bigint.BigInt)]
  rhs : @bigint.BigInt
}

///|
/// Branch-and-cut solver over `@lra.LraSolver` for `QF_LIA`, with GCD/HNF
/// Diophantine feasibility screening, Gomory fractional cuts, and MIR cuts.
struct LiaSolver {
  constraints : Array[IntConstraint]
  equalities : Array[IntConstraint]
  vars : Array[String]
  var_set : Map[String, Bool]
}

///|
/// Create an empty integer linear-arithmetic solver.
pub fn LiaSolver::new() -> LiaSolver {
  { constraints: [], equalities: [], vars: [], var_set: Map([]), }
}

///|
/// Add `sum(a_i * x_i) <= rhs`.
pub fn LiaSolver::add_le(
  self : LiaSolver,
  terms : Array[(String, @bigint.BigInt)],
  rhs : @bigint.BigInt,
) -> Unit {
  self.constraints.push({ terms, rhs, })
  for pair in terms {
    if !self.var_set.contains(pair.0) {
      self.var_set[pair.0] = true
      self.vars.push(pair.0)
    }
  }
}

///|
/// Add `sum(a_i * x_i) < rhs` by tightening the integer right-hand side.
pub fn LiaSolver::add_lt(
  self : LiaSolver,
  terms : Array[(String, @bigint.BigInt)],
  rhs : @bigint.BigInt,
) -> Unit {
  self.add_le(terms, rhs - @bigint.BigInt::from_int(1))
}

///|
/// Add equality `sum(a_i * x_i) == rhs`.
pub fn LiaSolver::add_eq(
  self : LiaSolver,
  terms : Array[(String, @bigint.BigInt)],
  rhs : @bigint.BigInt,
) -> Unit {
  self.equalities.push({ terms, rhs, })
  self.add_le(terms, rhs)
  self.add_le(terms.map(p => (p.0, -p.1)), -rhs)
}

///|
fn LiaSolver::solve_bnb(
  self : LiaSolver,
  extra : Array[IntConstraint],
  depth : Int32,
  nodes : Ref[Int32],
  max_nodes : Int32,
) -> Map[String, @bigint.BigInt]? {
  if depth > 48 || nodes.val >= max_nodes {
    return None
  }
  nodes.val = nodes.val + 1
  let lra = @lra.LraSolver::new()
  for c in self.constraints {
    let tc = tighten_gcd(c)
    lra.add_le(
      tc.terms.map(p => (p.0, frac_from_bigint(p.1))),
      frac_from_bigint(tc.rhs),
    )
  }
  for c in extra {
    let tc = tighten_gcd(c)
    lra.add_le(
      tc.terms.map(p => (p.0, frac_from_bigint(p.1))),
      frac_from_bigint(tc.rhs),
    )
  }
  guard lra.check() is Some(sol) else { return None }
  let mut branch_var : String? = None
  let mut branch_val = @moonnum.Fraction::of_int(@bigint.BigInt::from_int(0))
  let int_sol : Map[String, @bigint.BigInt] = Map([])
  for v in self.vars {
    let fv = sol
      .get(v)
      .unwrap_or(@moonnum.Fraction::of_int(@bigint.BigInt::from_int(0)))
    match is_integer_frac(fv) {
      Some(iv) => int_sol[v] = iv
      None =>
        if branch_var is None {
          branch_var = Some(v)
          branch_val = fv
        }
    }
  }
  match branch_var {
    None => Some(int_sol)
    Some(bv) => {
      // Try MIR-rounded tightening cut before branching on fractional row.
      let cut = mir_cut(
        [(bv, @moonnum.Fraction::of_int(@bigint.BigInt::from_int(1)))],
        branch_val,
      )
      let fl = cut.rhs
      let cl = fl + @bigint.BigInt::from_int(1)
      let left = extra.copy()
      left.push({ terms: [(bv, @bigint.BigInt::from_int(1))], rhs: fl, })
      if self.solve_bnb(left, depth + 1, nodes, max_nodes) is Some(ans) {
        return Some(ans)
      }
      let right = extra.copy()
      right.push({ terms: [(bv, @bigint.BigInt::from_int(-1))], rhs: -cl, })
      self.solve_bnb(right, depth + 1, nodes, max_nodes)
    }
  }
}

///|
/// Search for an integer solution using Diophantine screening and branch-and-cut.
pub fn LiaSolver::check(
  self : LiaSolver,
  max_nodes~ : Int32 = 2048,
) -> Map[String, @bigint.BigInt]? {
  for eq in self.equalities {
    if !diophantine_feasible(eq.terms, eq.rhs) {
      return None
    }
  }
  self.solve_bnb([], 0, { val: 0, }, max_nodes)
}

///|
/// CDCL(T) `TheoryPropagator` adapter coupling integer constraints directly to `@sat.CdclSolver`.
struct LiaPropagator {
  lit_map : Map[Int32, (IntConstraint, Bool)]
  active : Array[Int32]
  marks : Array[Int32]
  vars : Array[String]
}

///|
/// Create an empty `LiaPropagator` over the declared integer variable names.
pub fn LiaPropagator::new(vars : Array[String]) -> LiaPropagator {
  { lit_map: Map([]), active: [], marks: [], vars, }
}

///|
/// Bind DIMACS literal `lit` (and its negation) to integer inequality `constraint`.
pub fn LiaPropagator::bind_lit(
  self : LiaPropagator,
  lit : Int32,
  constraint : IntConstraint,
) -> Unit {
  self.lit_map[lit] = (constraint, true)
  self.lit_map[-lit] = (constraint, false)
}

///|
pub impl @ir.TheoryPropagator for LiaPropagator with fn name(_self) {
  "lia"
}

///|
pub impl @ir.TheoryPropagator for LiaPropagator with fn push(self) {
  self.marks.push(self.active.length())
}

///|
pub impl @ir.TheoryPropagator for LiaPropagator with fn pop(self, count) {
  for _i = 0; _i < count; _i = _i + 1 {
    guard self.marks.pop() is Some(m) else { break }
    while self.active.length() > m {
      let _ = self.active.pop()
    }
  }
}

///|
pub impl @ir.TheoryPropagator for LiaPropagator with fn on_assign(self, lit) {
  if self.lit_map.contains(lit) {
    self.active.push(lit)
  }
  []
}

///|
pub impl @ir.TheoryPropagator for LiaPropagator with fn check_final(self) {
  if self.active.length() == 0 {
    return None
  }
  let s = LiaSolver::new()
  for v in self.vars {
    s.add_le([(v, @bigint.BigInt::from_int(0))], @bigint.BigInt::from_int(0))
  }
  for lit in self.active {
    if self.lit_map.get(lit) is Some((c, pos)) {
      if pos {
        s.add_le(c.terms, c.rhs)
      } else {
        s.add_le(
          c.terms.map(p => (p.0, -p.1)),
          -c.rhs - @bigint.BigInt::from_int(1),
        )
      }
    }
  }
  match s.check() {
    Some(_) => None
    None => Some([self.active.map(l => -l)])
  }
}
