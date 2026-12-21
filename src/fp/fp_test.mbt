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
