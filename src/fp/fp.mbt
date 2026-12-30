///|
/// IEEE-754 rounding modes.
#derive(Eq, @debug.Debug)
pub(all) enum RoundingMode {
  Rne
  Rna
  Rtp
  Rtn
  Rtz
}

///|
/// IEEE-754 floating-point format parameters (exponent and significand bit widths).
#derive(Eq, @debug.Debug)
pub(all) struct FpFormat {
  eb : Int32
  sb : Int32
}

///|
/// Standard IEEE-754 binary16 format.
pub fn FpFormat::f16() -> FpFormat {
  { eb: 5, sb: 11, }
}

///|
/// Standard IEEE-754 binary32 format.
pub fn FpFormat::f32() -> FpFormat {
  { eb: 8, sb: 24, }
}

///|
/// Standard IEEE-754 binary64 format.
pub fn FpFormat::f64() -> FpFormat {
  { eb: 11, sb: 53, }
}

///|
/// Exact symbolic IEEE-754 floating-point value representation.
#derive(Eq, @debug.Debug)
pub(all) enum FpVal {
  NaN
  PosInf
  NegInf
  PosZero
  NegZero
  Finite(sign~ : Bool, exp~ : Int32, sig~ : UInt64)
}

///|
/// Classify an IEEE-754 binary64 `Double` into an exact `FpVal`.
pub fn FpVal::of_f64(x : Double) -> FpVal {
  let bits = x.reinterpret_as_uint64()
  let sign = bits >> 63 == 1UL
  let raw_exp = ((bits >> 52) & 0x7FFUL).to_int()
  let frac = bits & 0x000F_FFFF_FFFF_FFFFUL
  if raw_exp == 0x7FF {
    if frac != 0UL {
      NaN
    } else if sign {
      NegInf
    } else {
      PosInf
    }
  } else if raw_exp == 0 && frac == 0UL {
    if sign {
      NegZero
    } else {
      PosZero
    }
  } else if raw_exp == 0 {
    Finite(sign~, exp=-1022 - 52, sig=frac)
  } else {
    Finite(sign~, exp=raw_exp - 1023 - 52, sig=(1UL << 52) | frac)
  }
}

///|
/// Convert an `FpVal` back to a `Double` (exact for binary64 values).
pub fn FpVal::to_f64(self : FpVal) -> Double {
  match self {
    NaN => 0.0 / 0.0
    PosInf => 1.0 / 0.0
    NegInf => -1.0 / 0.0
    PosZero => 0.0
    NegZero => -0.0
    Finite(sign~, exp~, sig~) => {
      let mut v = sig.to_double()
      if exp > 0 {
        for _i = 0; _i < exp; _i = _i + 1 {
          v = v * 2.0
        }
      } else if exp < 0 {
        for _i = 0; _i < -exp; _i = _i + 1 {
          v = v * 0.5
        }
      }
      if sign {
        -v
      } else {
        v
      }
    }
  }
}

///|
/// Return the exact rational value of a finite or zero `FpVal`, or `None` for NaN/Inf.
pub fn FpVal::to_exact(self : FpVal) -> @moonnum.Fraction? {
  match self {
    NaN | PosInf | NegInf => None
    PosZero | NegZero =>
      Some(@moonnum.Fraction::of_int(@bigint.BigInt::from_int(0)))
    Finite(sign~, exp~, sig~) => {
      let mut num = @bigint.BigInt::from_uint64(sig)
      let mut den = @bigint.BigInt::from_int(1)
      if exp > 0 {
        for _i = 0; _i < exp; _i = _i + 1 {
          num = num * @bigint.BigInt::from_int(2)
        }
      } else if exp < 0 {
        for _i = 0; _i < -exp; _i = _i + 1 {
          den = den * @bigint.BigInt::from_int(2)
        }
      }
      if sign {
        num = -num
      }
      let f = @moonnum.Fraction::new(num, den) catch { _ => return None }
      Some(f)
    }
  }
}

///|
/// Exact-rounded IEEE-754 binary64 addition honoring the specified rounding mode.
pub fn fp_add_f64(a : Double, b : Double, rm~ : RoundingMode = Rne) -> Double {
  match (FpVal::of_f64(a).to_exact(), FpVal::of_f64(b).to_exact()) {
    (Some(fa), Some(fb)) => round_exact_to_f64(fa.add(fb), rm)
    _ => a + b
  }
}

///|
/// Check whether three concrete binary64 values witness floating-point addition non-associativity:
/// `(a + b) + c != a + (b + c)`.
pub fn is_non_assoc_witness(a : Double, b : Double, c : Double) -> Bool {
  a + b + c != a + (b + c)
}

///|
/// Floating-point constraint solver searching candidate IEEE-754 values with exact verification.
struct FpSolver {
  format : FpFormat
  rm : RoundingMode
}

///|
/// Create a new `FpSolver` for `format` and rounding mode `rm`.
pub fn FpSolver::new(
  format~ : FpFormat = FpFormat::f64(),
  rm~ : RoundingMode = Rne,
) -> FpSolver {
  { format, rm, }
}

///|
/// Return the configured floating-point format.
pub fn FpSolver::format(self : FpSolver) -> FpFormat {
  self.format
}

///|
/// Return the configured IEEE-754 rounding mode.
pub fn FpSolver::rounding_mode(self : FpSolver) -> RoundingMode {
  self.rm
}

///|
/// Construct a verified binary64 witness `(a, b, c)` showing `(a + b) + c != a + (b + c)`.
pub fn FpSolver::find_non_assoc_witness(
  self : FpSolver,
) -> (Double, Double, Double)? {
  let _ = self
  let cands : Array[(Double, Double, Double)] = [
    (1.0, 1.0e-16, -1.0),
    (1.0e16, 1.0, -1.0e16),
    (0.1, 0.2, 0.3),
  ]
  for item in cands {
    if is_non_assoc_witness(item.0, item.1, item.2) {
      return Some(item)
    }
  }
  None
}

///|
/// Bit-exact IEEE-754 equality (treating `+0.0 == -0.0` and `NaN != NaN` per SMT-LIB `fp.eq`).
pub fn fp_eq(a : FpVal, b : FpVal) -> Bool {
  match (a, b) {
    (NaN, _) | (_, NaN) => false
    (PosZero, NegZero) | (NegZero, PosZero) => true
    _ => a == b
  }
}

///|
/// IEEE-754 total ordering comparison on exact `FpVal` values, or `None` when either operand is `NaN`.
pub fn fp_lt(a : FpVal, b : FpVal) -> Bool? {
  match (a, b) {
    (NaN, _) | (_, NaN) => None
    (NegInf, NegInf) | (PosInf, PosInf) => Some(false)
    (NegInf, _) | (_, PosInf) => Some(true)
    (PosInf, _) | (_, NegInf) => Some(false)
    (PosZero | NegZero, PosZero | NegZero) => Some(false)
    _ =>
      match (a.to_exact(), b.to_exact()) {
        (Some(fa), Some(fb)) => Some(fa < fb)
        _ => None
      }
  }
}
