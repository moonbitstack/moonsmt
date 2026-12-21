///|
test "MaxSatSolver finds optimal unit and weighted solutions" {
  let s = @maxsat.MaxSatSolver::new()
  s.add_hard([1, 2])
  s.add_soft([-1])
  s.add_soft([-2])
  match s.solve() {
    Optimal(cost~, ..) => assert_eq(cost, 1L)
    Unsat => assert_true(false)
  }
  let w = @maxsat.MaxSatSolver::new()
  w.add_hard([1, 2])
  w.add_soft([-1], weight=5L)
  w.add_soft([-2], weight=2L)
  match w.solve() {
    Optimal(cost~, model~) => {
      assert_eq(cost, 2L)
      assert_false(model[1])
      assert_true(model[2])
    }
    Unsat => assert_true(false)
  }
}
