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

///|
test "verify_btor2 handles combinational not/and gates and constraints" {
  // s starts 0, next(s) = and(s, not(s)) = 0 always, bad = s -> safe
  let safe_btor = @verify.parse_btor2(
    "1 sort bitvec 1\n2 zero 1\n3 state 1 s\n4 not 1 3\n5 and 1 3 4\n6 init 1 3 2\n7 next 1 3 5\n8 bad 3\n",
  )
  assert_true(@verify.verify_btor2(safe_btor, bound=3) is Safe(_))
  // s starts 0, next(s) = not(s), bad = s -> unsafe at step 1
  let bad_btor = @verify.parse_btor2(
    "1 sort bitvec 1\n2 zero 1\n3 state 1 s\n4 not 1 3\n5 init 1 3 2\n6 next 1 3 4\n7 bad 3\n",
  )
  assert_true(@verify.verify_btor2(bad_btor, bound=3) is Unsafe(_))
}
