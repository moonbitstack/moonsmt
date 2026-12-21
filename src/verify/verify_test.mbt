///|
test "BMC, k-induction and IC3/PDR verify safe and unsafe systems" {
  // Safe system: x starts false, always stays false; bad is x = true
  let safe_sys : @verify.TransSystem = {
    num_vars: 1,
    init: [[-1]],
    trans: [[1, -2], [-1, 2]],
    bad: [[1]],
  }
  match @verify.ic3_pdr(safe_sys) {
    Safe(invariant~) =>
      assert_true(@verify.verify_inductive_invariant(safe_sys, invariant))
    _ => assert_true(false)
  }
  assert_true(@verify.k_induction(safe_sys, 1) is Safe(_))
  // Unsafe system: x flips false -> true; bad is x = true
  let bad_sys : @verify.TransSystem = {
    num_vars: 1,
    init: [[-1]],
    trans: [[1, 2]],
    bad: [[1]],
  }
  assert_true(@verify.bmc(bad_sys, 2) is Unsafe(_))
}
