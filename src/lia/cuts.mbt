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
/// Generate a Mixed-Integer Rounding (MIR) cut from a rational inequality row
/// `sum(a_i * x_i) <= rhs` with integer variables `x_i`.
pub fn mir_cut(
  row : Array[(String, @moonnum.Fraction)],
  rhs : @moonnum.Fraction,
) -> IntConstraint {
  let b_fl = rhs.floor_big()
  let f0 = rhs.sub(frac_from_bigint(b_fl))
  let zero = @moonnum.Fraction::of_int(@bigint.BigInt::from_int(0))
  if f0 <= zero {
    return gomory_cut(row, rhs)
  }
  let terms : Array[(String, @bigint.BigInt)] = []
  let one = @bigint.BigInt::from_int(1)
  for pair in row {
    let a_fl = pair.1.floor_big()
    let fj = pair.1.sub(frac_from_bigint(a_fl))
    if fj <= f0 {
      terms.push((pair.0, a_fl))
    } else {
      terms.push((pair.0, a_fl + one))
    }
  }
  { terms, rhs: b_fl, }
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
