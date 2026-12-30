///|
/// Standard IEEE-754 bfloat16 format (8 exponent bits, 8 significand bits incl. hidden bit).
pub fn FpFormat::bf16() -> FpFormat {
  { eb: 8, sb: 8, }
}

///|
/// Standard IEEE-754 binary128 format (15 exponent bits, 113 significand bits incl. hidden bit).
pub fn FpFormat::f128() -> FpFormat {
  { eb: 15, sb: 113, }
}

///|
/// Exact-rounded binary64 square root honoring rounding mode `rm`.
/// Uses Newton-Raphson in `Double` followed by exact rational residual verification
/// (`y^2` vs `x`) to pick the correctly rounded neighbor under `rm`.
pub fn fp_sqrt_f64(x : Double, rm~ : RoundingMode = Rne) -> Double {
  if x != x || x < 0.0 {
    return 0.0 / 0.0
  }
  if x == 0.0 || x == 1.0 / 0.0 {
    return x
  }
  let base = x.sqrt()
  guard FpVal::of_f64(x).to_exact() is Some(ex) else { return base }
  guard FpVal::of_f64(base).to_exact() is Some(eb) else { return base }
  let sq = eb.mul(eb)
  if sq == ex {
    return base
  }
  match rm {
    Rtp => if sq < ex { next_up_f64(base) } else { base }
    Rtn | Rtz => if sq > ex { next_down_f64(base) } else { base }
    Rne | Rna => {
      let lo = if sq > ex { next_down_f64(base) } else { base }
      let hi = if sq < ex { next_up_f64(base) } else { base }
      guard (FpVal::of_f64(lo).to_exact(), FpVal::of_f64(hi).to_exact())
        is (Some(elo), Some(ehi)) else {
        return base
      }
      let d_lo = abs_frac(ex.sub(elo.mul(elo)))
      let d_hi = abs_frac(ehi.mul(ehi).sub(ex))
      if d_hi < d_lo {
        hi
      } else if d_lo < d_hi {
        lo
      } else {
        match rm {
          Rna => hi
          Rne => if (lo.reinterpret_as_uint64() & 1UL) == 0UL { lo } else { hi }
          _ => base
        }
      }
    }
  }
}

///|
/// Round a binary64 value to an integral floating-point value under rounding mode `rm`.
pub fn fp_round_to_integral(x : Double, rm~ : RoundingMode = Rne) -> Double {
  if x != x || x == 0.0 || x == 1.0 / 0.0 || x == -1.0 / 0.0 {
    return x
  }
  let fl = x.floor()
  let cl = x.ceil()
  if fl == cl {
    return x
  }
  match rm {
    Rtp => cl
    Rtn => fl
    Rtz => if x >= 0.0 { fl } else { cl }
    Rna => {
      let frac = x - fl
      if frac > 0.5 {
        cl
      } else if frac < 0.5 {
        fl
      } else if x >= 0.0 {
        cl
      } else {
        fl
      }
    }
    Rne => {
      let frac = x - fl
      if frac > 0.5 {
        cl
      } else if frac < 0.5 {
        fl
      } else {
        // Tie to even integer.
        let fl_i = fl.to_int64()
        if fl_i % 2L == 0L {
          fl
        } else {
          cl
        }
      }
    }
  }
}

///|
/// Convert a finite `FpVal` to an exact rational value (`fp.to_real`).
pub fn fp_to_real(v : FpVal) -> @moonnum.Fraction? {
  v.to_exact()
}

///|
/// Convert a binary64 `FpVal` to an unsigned `width`-bit integer (`fp.to_ubv`),
/// returning `None` for NaN, infinities, negative values (other than `-0.0`), or overflow.
pub fn fp_to_ubv(v : FpVal, width : Int32, rm~ : RoundingMode = Rtz) -> UInt64? {
  if width <= 0 || width > 64 {
    return None
  }
  match v {
    NaN | PosInf | NegInf => None
    PosZero | NegZero => Some(0UL)
    _ => {
      let r = fp_round_to_integral(v.to_f64(), rm~)
      if r < 0.0 {
        return None
      }
      let max_v = if width == 64 {
        0xFFFF_FFFF_FFFF_FFFFUL.to_double()
      } else {
        ((1UL << width) - 1UL).to_double()
      }
      if r > max_v {
        return None
      }
      Some(r.to_uint64())
    }
  }
}

///|
/// Convert a binary64 `FpVal` to a signed `width`-bit two's-complement integer (`fp.to_sbv`),
/// returning `None` for NaN, infinities, or out-of-range values.
pub fn fp_to_sbv(v : FpVal, width : Int32, rm~ : RoundingMode = Rtz) -> Int64? {
  if width <= 0 || width > 64 {
    return None
  }
  match v {
    NaN | PosInf | NegInf => None
    PosZero | NegZero => Some(0L)
    _ => {
      let r = fp_round_to_integral(v.to_f64(), rm~)
      let hi = if width == 64 {
        9223372036854775807.0
      } else {
        ((1L << (width - 1)) - 1L).to_double()
      }
      let lo = if width == 64 {
        -9223372036854775808.0
      } else {
        (-(1L << (width - 1))).to_double()
      }
      if r < lo || r > hi {
        return None
      }
      Some(r.to_int64())
    }
  }
}
