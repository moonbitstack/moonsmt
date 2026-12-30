///|
/// Round an exact rational value to the nearest IEEE-754 binary64 `Double`
/// honoring all five SMT-LIB rounding modes (`Rne`, `Rna`, `Rtp`, `Rtn`, `Rtz`).
pub fn round_exact_to_f64(val : @moonnum.Fraction, rm : RoundingMode) -> Double {
  let zero = @moonnum.Fraction::of_int(@bigint.BigInt::from_int(0))
  if val == zero {
    return 0.0
  }
  let base = val.to_double() catch { _ => return 0.0 }
  let base_fp = FpVal::of_f64(base)
  guard base_fp.to_exact() is Some(exact_base) else { return base }
  if exact_base == val {
    return base
  }
  let neg = val < zero
  match rm {
    Rtp => if val > exact_base { next_up_f64(base) } else { base }
    Rtn => if val < exact_base { next_down_f64(base) } else { base }
    Rtz =>
      if neg && val < exact_base {
        base
      } else if neg && val > exact_base {
        next_up_f64(base)
      } else if !neg && val < exact_base {
        next_down_f64(base)
      } else {
        base
      }
    Rne => {
      let half_step = next_up_f64(base)
      let low_step = next_down_f64(base)
      guard (
          FpVal::of_f64(half_step).to_exact(),
          FpVal::of_f64(low_step).to_exact(),
        )
        is (Some(exact_up), Some(exact_lo)) else {
        return base
      }
      let d_cur = abs_frac(val.sub(exact_base))
      let d_up = abs_frac(val.sub(exact_up))
      let d_lo = abs_frac(val.sub(exact_lo))
      if d_up < d_cur {
        half_step
      } else if d_lo < d_cur {
        low_step
      } else if d_up == d_cur && (base.reinterpret_as_uint64() & 1UL) == 1UL {
        half_step
      } else if d_lo == d_cur && (base.reinterpret_as_uint64() & 1UL) == 1UL {
        low_step
      } else {
        base
      }
    }
    Rna => {
      let half_step = next_up_f64(base)
      guard FpVal::of_f64(half_step).to_exact() is Some(exact_up) else {
        return base
      }
      let low_step = next_down_f64(base)
      guard FpVal::of_f64(low_step).to_exact() is Some(exact_lo) else {
        return base
      }
      let d_cur = abs_frac(val.sub(exact_base))
      let d_up = abs_frac(val.sub(exact_up))
      let d_lo = abs_frac(val.sub(exact_lo))
      if d_up == d_cur && !neg {
        half_step
      } else if d_lo == d_cur && neg {
        low_step
      } else {
        base
      }
    }
  }
}

///|
fn abs_frac(f : @moonnum.Fraction) -> @moonnum.Fraction {
  let z = @moonnum.Fraction::of_int(@bigint.BigInt::from_int(0))
  if f < z {
    -f
  } else {
    f
  }
}

///|
/// Return the next representable binary64 value strictly greater than `x`.
fn next_up_f64(x : Double) -> Double {
  if x != x {
    return x
  }
  if x == 0.0 {
    return 1UL.reinterpret_as_double()
  }
  let bits = x.reinterpret_as_uint64()
  if x > 0.0 {
    (bits + 1UL).reinterpret_as_double()
  } else {
    (bits - 1UL).reinterpret_as_double()
  }
}

///|
/// Return the next representable binary64 value strictly less than `x`.
fn next_down_f64(x : Double) -> Double {
  -next_up_f64(-x)
}

///|
/// Exact-rounded binary64 subtraction under rounding mode `rm`.
pub fn fp_sub_f64(a : Double, b : Double, rm~ : RoundingMode = Rne) -> Double {
  fp_add_f64(a, -b, rm~)
}

///|
/// Exact-rounded binary64 multiplication under rounding mode `rm`.
pub fn fp_mul_f64(a : Double, b : Double, rm~ : RoundingMode = Rne) -> Double {
  match (FpVal::of_f64(a).to_exact(), FpVal::of_f64(b).to_exact()) {
    (Some(fa), Some(fb)) => round_exact_to_f64(fa.mul(fb), rm)
    _ => a * b
  }
}

///|
/// Exact-rounded binary64 division under rounding mode `rm`.
pub fn fp_div_f64(a : Double, b : Double, rm~ : RoundingMode = Rne) -> Double {
  match (FpVal::of_f64(a).to_exact(), FpVal::of_f64(b).to_exact()) {
    (Some(fa), Some(fb)) => {
      let q = fa.divide(fb) catch { _ => return a / b }
      round_exact_to_f64(q, rm)
    }
    _ => a / b
  }
}

///|
/// Single-rounding fused multiply-add `a * b + c` under rounding mode `rm`.
pub fn fp_fma_f64(
  a : Double,
  b : Double,
  c : Double,
  rm~ : RoundingMode = Rne,
) -> Double {
  match
    (
      FpVal::of_f64(a).to_exact(),
      FpVal::of_f64(b).to_exact(),
      FpVal::of_f64(c).to_exact(),
    ) {
    (Some(fa), Some(fb), Some(fc)) => round_exact_to_f64(fa.mul(fb).add(fc), rm)
    _ => a * b + c
  }
}

///|
/// Classification predicates aligned with SMT-LIB `QF_FP`.
pub fn fp_is_nan(v : FpVal) -> Bool {
  v is NaN
}

///|
/// Return `true` when `v` is positive or negative infinity.
pub fn fp_is_inf(v : FpVal) -> Bool {
  v is (PosInf | NegInf)
}

///|
/// Return `true` when `v` is positive or negative zero.
pub fn fp_is_zero(v : FpVal) -> Bool {
  v is (PosZero | NegZero)
}

///|
/// Return `true` when `v` is a finite IEEE-754 binary64 subnormal value.
pub fn fp_is_subnormal(v : FpVal) -> Bool {
  match v {
    Finite(exp~, sig~, ..) => exp == -1022 - 52 && sig < 1UL << 52
    _ => false
  }
}

///|
/// IEEE-754 minimum returning the non-NaN operand when one input is `NaN`.
pub fn fp_min(a : FpVal, b : FpVal) -> FpVal {
  match (a, b) {
    (NaN, x) | (x, NaN) => x
    (NegZero, PosZero) | (PosZero, NegZero) => NegZero
    _ =>
      match fp_lt(a, b) {
        Some(true) => a
        _ => b
      }
  }
}

///|
/// IEEE-754 maximum returning the non-NaN operand when one input is `NaN`.
pub fn fp_max(a : FpVal, b : FpVal) -> FpVal {
  match (a, b) {
    (NaN, x) | (x, NaN) => x
    (NegZero, PosZero) | (PosZero, NegZero) => PosZero
    _ =>
      match fp_lt(a, b) {
        Some(true) => b
        _ => a
      }
  }
}
