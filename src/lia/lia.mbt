///|
/// Linear integer constraint `sum(a_i * x_i) <= rhs` (with integer coefficients and rhs).
pub(all) struct IntConstraint {
  terms : Array[(String, @bigint.BigInt)]
  rhs : @bigint.BigInt
}

///|
/// Branch-and-bound solver over `@lra.LraSolver` for `QF_LIA`.
pub struct LiaSolver {
  priv constraints : Array[IntConstraint]
  priv vars : Array[String]
  priv var_set : Map[String, Bool]
}

///|
/// Create an empty integer linear-arithmetic solver.
pub fn LiaSolver::new() -> LiaSolver {
  { constraints: [], vars: [], var_set: Map([]), }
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
  self.add_le(terms, rhs)
  self.add_le(terms.map(p => (p.0, -p.1)), -rhs)
}

///|
fn frac_from_bigint(b : @bigint.BigInt) -> @moonnum.Fraction {
  @moonnum.Fraction::of_int(b)
}

///|
fn is_integer_frac(f : @moonnum.Fraction) -> @bigint.BigInt? {
  if f.is_integer() {
    Some(f.floor_big())
  } else {
    None
  }
}

///|
fn LiaSolver::solve_bnb(
  self : LiaSolver,
  extra : Array[IntConstraint],
  depth : Int32,
  nodes : Ref[Int32],
) -> Map[String, @bigint.BigInt]? {
  if depth > 24 || nodes.val >= 512 {
    return None
  }
  nodes.val = nodes.val + 1
  let lra = @lra.LraSolver::new()
  for c in self.constraints {
    lra.add_le(
      c.terms.map(p => (p.0, frac_from_bigint(p.1))),
      frac_from_bigint(c.rhs),
    )
  }
  for c in extra {
    lra.add_le(
      c.terms.map(p => (p.0, frac_from_bigint(p.1))),
      frac_from_bigint(c.rhs),
    )
  }
  guard lra.check() is Some(sol) else { return None }
  // Check if all variables are already integers.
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
      let fl = branch_val.floor_big()
      let cl = fl + @bigint.BigInt::from_int(1)
      let left = extra.copy()
      left.push({ terms: [(bv, @bigint.BigInt::from_int(1))], rhs: fl, })
      if self.solve_bnb(left, depth + 1, nodes) is Some(ans) {
        return Some(ans)
      }
      let right = extra.copy()
      right.push({ terms: [(bv, @bigint.BigInt::from_int(-1))], rhs: -cl, })
      self.solve_bnb(right, depth + 1, nodes)
    }
  }
}

///|
/// Search for an integer solution, returning assignments or `None` when infeasible or bounds are exceeded.
pub fn LiaSolver::check(self : LiaSolver) -> Map[String, @bigint.BigInt]? {
  self.solve_bnb([], 0, { val: 0, })
}
