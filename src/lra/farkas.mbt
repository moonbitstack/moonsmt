///|
/// Linear constraint `sum(coeffs[i] * x[vars[i]]) <= rhs` (or `<` when `strict = true`).
pub(all) struct LinearConstraint {
  terms : Array[(String, @moonnum.Fraction)]
  rhs : @moonnum.Fraction
  strict : Bool
}

///|
fn frac_zero() -> @moonnum.Fraction {
  @moonnum.Fraction::of_int(@bigint.BigInt::from_int(0))
}

///|
fn frac_one() -> @moonnum.Fraction {
  @moonnum.Fraction::of_int(@bigint.BigInt::from_int(1))
}

///|
fn frac_pair(num : Int64, den : Int64) -> @moonnum.Fraction {
  @moonnum.Fraction::new(
    @bigint.BigInt::from_int64(num),
    @bigint.BigInt::from_int64(den),
  ) catch {
    _ => frac_zero()
  }
}

///|
fn is_frac_zero(f : @moonnum.Fraction) -> Bool {
  f == frac_zero()
}

///|
fn delta_from_frac(f : @moonnum.Fraction) -> @moonnum.DeltaRational {
  @moonnum.DeltaRational::of_fraction(f)
}

///|
fn delta_zero() -> @moonnum.DeltaRational {
  @moonnum.DeltaRational::zero()
}

///|
/// Result of checking linear feasibility with optional automatic Farkas witness.
pub(all) enum LraResult {
  Sat(Map[String, @moonnum.Fraction])
  Unsat(multipliers~ : Array[@moonnum.Fraction])
}

///|
/// Verify a Farkas infeasibility certificate `y >= 0`.
pub fn verify_farkas(
  constraints : Array[LinearConstraint],
  multipliers : Array[@moonnum.Fraction],
) -> Bool {
  if constraints.length() != multipliers.length() {
    return false
  }
  let coeff_sum : Map[String, @moonnum.Fraction] = Map([])
  let mut rhs_sum = frac_zero()
  let mut any_strict = false
  for i = 0; i < constraints.length(); i = i + 1 {
    let y = multipliers[i]
    if y < frac_zero() {
      return false
    }
    let c = constraints[i]
    if c.strict && !is_frac_zero(y) {
      any_strict = true
    }
    rhs_sum = rhs_sum.add(y.mul(c.rhs))
    for pair in c.terms {
      let prev = coeff_sum.get(pair.0).unwrap_or(frac_zero())
      coeff_sum[pair.0] = prev.add(y.mul(pair.1))
    }
  }
  for _, v in coeff_sum {
    if !is_frac_zero(v) {
      return false
    }
  }
  if any_strict {
    rhs_sum <= frac_zero()
  } else {
    rhs_sum < frac_zero()
  }
}

///|
/// Construct a Farkas multiplier vector from a contradictory bound pair on a single variable.
fn single_var_farkas(
  constraints : Array[LinearConstraint],
  lo_idx : Int32,
  hi_idx : Int32,
) -> Array[@moonnum.Fraction] {
  let mults : Array[@moonnum.Fraction] = Array::make(
    constraints.length(),
    frac_zero(),
  )
  if lo_idx >= 0 &&
    hi_idx >= 0 &&
    lo_idx < constraints.length() &&
    hi_idx < constraints.length() {
    let c_lo = constraints[lo_idx]
    let c_hi = constraints[hi_idx]
    if c_lo.terms.length() == 1 && c_hi.terms.length() == 1 {
      let a_lo = c_lo.terms[0].1
      let a_hi = c_hi.terms[0].1
      let abs_lo = if a_lo < frac_zero() { -a_lo } else { a_lo }
      let abs_hi = if a_hi < frac_zero() { -a_hi } else { a_hi }
      if !is_frac_zero(abs_lo) && !is_frac_zero(abs_hi) {
        let inv_lo = abs_lo.reciprocal() catch { _ => frac_one() }
        let inv_hi = abs_hi.reciprocal() catch { _ => frac_one() }
        mults[lo_idx] = inv_lo
        mults[hi_idx] = inv_hi
      }
    }
  }
  mults
}
