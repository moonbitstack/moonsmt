///|
test "ASP stable models handle negative cycles and reject positive self-loops" {
  // a :- not b. b :- not a. -> two stable models: {a} and {b}
  let prog : @asp.AspProgram = {
    num_atoms: 2,
    rules: [{ head: 1, pos: [], neg: [2], }, { head: 2, pos: [], neg: [1], }],
  }
  let models = @asp.solve_stable_models(prog)
  assert_eq(models.length(), 2)
  assert_true(models.contains([1]))
  assert_true(models.contains([2]))
  // a :- a. -> only empty model {} (positive self-loop is unfounded)
  let self_loop : @asp.AspProgram = {
    num_atoms: 1,
    rules: [{ head: 1, pos: [1], neg: [], }],
  }
  let sm = @asp.solve_stable_models(self_loop)
  assert_eq(sm, [[]])
  // Minimal ASPIF parse test
  let parsed = @asp.parse_aspif(
    "asp 1 0 0\n1 0 1 1 0 1 -2\n1 0 1 2 0 1 -1\n0\n",
  )
  assert_eq(@asp.solve_stable_models(parsed).length(), 2)
}
