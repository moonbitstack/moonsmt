///|
test "ArrSolver read-over-write axioms" {
  let s = @arr.ArrSolver::new()
  s.add(SelectEq(Store(Var("a"), 1, 42), 1, 42))
  s.add(SelectEq(Store(Var("a"), 1, 42), 2, 7))
  assert_true(s.check() is Sat(_))
  let bad = @arr.ArrSolver::new()
  bad.add(SelectEq(Store(Var("a"), 1, 42), 1, 99))
  assert_true(bad.check() is Unsat)
}
