///|
test "OmtSolver minimizes and count_models counts box points" {
  // x >= 2, y >= 3, x + y <= 10, minimize x + y => 5
  let s = @omt.OmtSolver::new()
  s.add_le([("x", -1N)], -2N)
  s.add_le([("y", -1N)], -3N)
  s.add_le([("x", 1N), ("y", 1N)], 10N)
  s.add_objective({ dir: Minimize, terms: [("x", 1N), ("y", 1N)], })
  match s.solve() {
    Optimal(value~, ..) => assert_eq(value, 5N)
    _ => assert_true(false)
  }
  // x in [0, 2], y in [0, 2], x + y <= 2 => (0,0),(0,1),(0,2),(1,0),(1,1),(2,0) = 6
  let cnt = @omt.count_models([{ terms: [("x", 1N), ("y", 1N)], rhs: 2N, }], [
    ("x", 0, 2),
    ("y", 0, 2),
  ])
  assert_eq(cnt, 6L)
}
