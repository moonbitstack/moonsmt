///|
test "Presburger, quadratic real, and QBF quantifier elimination" {
  assert_true(
    @qe.qe_presburger_exists([
      { is_lower: true, coeff: 2N, bound: 3N, },
      { is_lower: false, coeff: 1N, bound: 2N, },
    ]),
  )
  assert_false(
    @qe.qe_presburger_exists([
      { is_lower: true, coeff: 2N, bound: 3N, },
      { is_lower: false, coeff: 2N, bound: 3N, },
    ]),
  )
  assert_true(@qe.qe_real_quadratic_exists(1.0, 0.0, -4.0))
  assert_false(@qe.qe_real_quadratic_exists(1.0, 0.0, 4.0))
  // forall x exists y. (x != y)  => clauses [1, 2], [-1, -2]
  assert_true(
    @qe.qe_qbf(
      [{ is_forall: true, vars: [1], }, { is_forall: false, vars: [2], }],
      [[1, 2], [-1, -2]],
    ),
  )
  // exists y forall x. (x = y) is false
  assert_false(
    @qe.qe_qbf(
      [{ is_forall: false, vars: [2], }, { is_forall: true, vars: [1], }],
      [[1, -2], [-1, 2]],
    ),
  )
}
