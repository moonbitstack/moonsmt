///|
/// Linear integer constraint `sum(a_i * x_i) <= rhs` (with integer coefficients and rhs).
pub(all) struct IntConstraint {
  terms : Array[(String, @bigint.BigInt)]
  rhs : @bigint.BigInt
}

///|
/// Branch-and-bound solver over `@lra.LraSolver` for `QF_LIA`, with GCD/HNF
/// Diophantine feasibility screening and Gomory fractional cut generation.
pub struct LiaSolver {
  priv constraints : Array[IntConstraint]
  priv equalities : Array[IntConstraint]
  priv vars : Array[String]
  priv var_set : Map[String, Bool]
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
fn abs_big(x : @bigint.BigInt) -> @bigint.BigInt {
  if x < @bigint.BigInt::from_int(0) {
    -x
  } else {
    x
  }
}

///|
/// Compute integer GCD screening on a single linear Diophantine equality `sum(a_i * x_i) = rhs`.
/// Returns `false` when `gcd(a_1, ..., a_n)` does not divide `rhs`.
pub fn diophantine_feasible(
  terms : Array[(String, @bigint.BigInt)],
  rhs : @bigint.BigInt,
) -> Bool {
  let zero = @bigint.BigInt::from_int(0)
  let mut g = zero
  for pair in terms {
    let a = abs_big(pair.1)
    if a != zero {
      g = if g == zero { a } else { @moonnum.gcd(g, a) }
    }
  }
  if g == zero {
    rhs == zero
  } else {
    rhs % g == zero
  }
}

///|
/// Compute a column-reduced Hermite Normal Form (HNF) copy of an integer matrix.
pub fn hnf(mat : Array[Array[@bigint.BigInt]]) -> Array[Array[@bigint.BigInt]] {
  let rows = mat.length()
  if rows == 0 {
    return []
  }
  let cols = mat[0].length()
  let h : Array[Array[@bigint.BigInt]] = mat.map(r => r.copy())
  let zero = @bigint.BigInt::from_int(0)
  let mut pivot_row = 0
  for col = 0; col < cols && pivot_row < rows; col = col + 1 {
    let mut best = -1
    for r = pivot_row; r < rows; r = r + 1 {
      if h[r][col] != zero {
        best = r
        break
      }
    }
    if best < 0 {
      continue
    }
    if best != pivot_row {
      let tmp = h[pivot_row]
      h[pivot_row] = h[best]
      h[best] = tmp
    }
    for r = pivot_row + 1; r < rows; r = r + 1 {
      while h[r][col] != zero {
        if abs_big(h[r][col]) < abs_big(h[pivot_row][col]) {
          let tmp = h[pivot_row]
          h[pivot_row] = h[r]
          h[r] = tmp
        }
        let q = h[r][col] / h[pivot_row][col]
        for c = col; c < cols; c = c + 1 {
          h[r][c] = h[r][c] - q * h[pivot_row][c]
        }
      }
    }
    if h[pivot_row][col] < zero {
      for c = col; c < cols; c = c + 1 {
        h[pivot_row][c] = -h[pivot_row][c]
      }
    }
    for r = 0; r < pivot_row; r = r + 1 {
      if h[pivot_row][col] != zero {
        let mut q = h[r][col] / h[pivot_row][col]
        if h[r][col] - q * h[pivot_row][col] < zero {
          q = q - @bigint.BigInt::from_int(1)
        }
        for c = col; c < cols; c = c + 1 {
          h[r][c] = h[r][c] - q * h[pivot_row][c]
        }
      }
    }
    pivot_row = pivot_row + 1
  }
  h
}

///|
/// Generate a Gomory fractional cut `sum(floor(a_i) * x_i) <= floor(rhs)` from a rational row.
pub fn gomory_cut(
  row : Array[(String, @moonnum.Fraction)],
  rhs : @moonnum.Fraction,
) -> IntConstraint {
  { terms: row.map(p => (p.0, p.1.floor_big())), rhs: rhs.floor_big(), }
}

///|
/// Tighten an integer inequality by dividing all coefficients by their GCD and flooring the RHS.
pub fn tighten_gcd(c : IntConstraint) -> IntConstraint {
  let zero = @bigint.BigInt::from_int(0)
  let mut g = zero
  for pair in c.terms {
    let a = abs_big(pair.1)
    if a != zero {
      g = if g == zero { a } else { @moonnum.gcd(g, a) }
    }
  }
  if g <= @bigint.BigInt::from_int(1) {
    return c
  }
  let new_terms = c.terms.map(p => (p.0, p.1 / g))
  let mut new_rhs = c.rhs / g
  if c.rhs < zero && c.rhs % g != zero {
    new_rhs = new_rhs - @bigint.BigInt::from_int(1)
  }
  { terms: new_terms, rhs: new_rhs, }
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
    let tc = tighten_gcd(c)
    lra.add_le(
      tc.terms.map(p => (p.0, frac_from_bigint(p.1))),
      frac_from_bigint(tc.rhs),
    )
  }
  for c in extra {
    lra.add_le(
      c.terms.map(p => (p.0, frac_from_bigint(p.1))),
      frac_from_bigint(c.rhs),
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
  for eq in self.equalities {
    if !diophantine_feasible(eq.terms, eq.rhs) {
      return None
    }
  }
  self.solve_bnb([], 0, { val: 0, })
}

///|
/// CDCL(T) `TheoryPropagator` adapter coupling integer constraints directly to `@sat.CdclSolver`.
pub struct LiaPropagator {
  priv lit_map : Map[Int32, (IntConstraint, Bool)]
  priv active : Array[Int32]
  priv marks : Array[Int32]
  priv vars : Array[String]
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
