///|
test "FpVal exact conversion and non-associativity witness" {
  let z_pos = @fp.FpVal::of_f64(0.0)
  let z_neg = @fp.FpVal::of_f64(-0.0)
  assert_true(@fp.fp_eq(z_pos, z_neg))
  assert_false(@fp.fp_eq(NaN, NaN))
  let half = @fp.FpVal::of_f64(0.5)
  assert_eq(half.to_f64(), 0.5)
  assert_true(half.to_exact() is Some(_))
  let s = @fp.FpSolver::new()
  guard s.find_non_assoc_witness() is Some((a, b, c)) else {
    assert_true(false)
    return
  }
  assert_true(@fp.is_non_assoc_witness(a, b, c))
}

///|
test "FP sqrt, roundToIntegral, formats, and BV/Real conversions" {
  assert_eq(@fp.FpFormat::bf16().eb, 8)
  assert_eq(@fp.FpFormat::f128().sb, 113)
  assert_eq(@fp.fp_sqrt_f64(9.0), 3.0)
  let s_up = @fp.fp_sqrt_f64(2.0, rm=@fp.RoundingMode::Rtp)
  let s_dn = @fp.fp_sqrt_f64(2.0, rm=@fp.RoundingMode::Rtn)
  assert_true(s_up > s_dn)
  assert_eq(@fp.fp_round_to_integral(2.5, rm=@fp.RoundingMode::Rne), 2.0)
  assert_eq(@fp.fp_round_to_integral(3.5, rm=@fp.RoundingMode::Rne), 4.0)
  assert_eq(@fp.fp_round_to_integral(2.5, rm=@fp.RoundingMode::Rna), 3.0)
  assert_eq(
    @fp.fp_to_ubv(@fp.FpVal::of_f64(42.7), 8, rm=@fp.RoundingMode::Rtz),
    Some(42UL),
  )
  assert_eq(@fp.fp_to_ubv(@fp.FpVal::of_f64(-1.0), 8), None)
  assert_eq(
    @fp.fp_to_sbv(@fp.FpVal::of_f64(-5.9), 8, rm=@fp.RoundingMode::Rtz),
    Some(-5L),
  )
  assert_true(@fp.fp_to_real(@fp.FpVal::of_f64(1.5)) is Some(_))
}
