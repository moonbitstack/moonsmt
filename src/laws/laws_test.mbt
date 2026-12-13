///|
test "moonsmt formal laws" {
  assert_eq(@laws.status_code(true, false), 1)
  assert_eq(@laws.status_code(false, true), 0)
  assert_eq(@laws.status_code(false, false), 2)
  assert_eq(@laws.push_pop_depth(1, 2, 1), 2)
  assert_eq(@laws.budget_remaining(100, 40), 60)
  assert_eq(@laws.budget_remaining(100, 150), 0)
}
