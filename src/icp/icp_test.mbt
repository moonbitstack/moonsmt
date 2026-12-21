///|
test "IcpSolver contracts bounds and reports premise conflict" {
  let box = @icp.ReasonedBox::new()
  let two = @moonnum.Fraction::of_int(2N)
  let five = @moonnum.Fraction::of_int(5N)
  let one = @moonnum.Fraction::of_int(1N)
  assert_true(box.tighten("x", { lo: two, hi: five, }, 10))
  let solver = @icp.IcpSolver::new()
  solver.add_constraint(20, Var("x"), one)
  match solver.propagate(box) {
    Conflict(premises) => {
      assert_true(premises.contains(10))
      assert_true(premises.contains(20))
    }
    Contracted => assert_true(false)
  }
}
