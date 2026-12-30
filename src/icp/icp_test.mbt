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

///|
test "IcpSolver HC4 backward contraction narrows Add and Sub" {
  let box = @icp.ReasonedBox::new()
  let zero = @moonnum.Fraction::of_int(0N)
  let ten = @moonnum.Fraction::of_int(10N)
  let four = @moonnum.Fraction::of_int(4N)
  let three = @moonnum.Fraction::of_int(3N)
  assert_true(box.tighten("x", { lo: zero, hi: ten, }, 1))
  assert_true(box.tighten("y", { lo: three, hi: ten, }, 2))
  let solver = @icp.IcpSolver::new()
  solver.add_constraint(3, Add(Var("x"), Var("y")), four)
  match solver.propagate(box) {
    Contracted => {
      guard box.get("x") is Some(ix) else {
        assert_true(false)
        return
      }
      assert_true(ix.hi <= @moonnum.Fraction::of_int(1N))
    }
    Conflict(_) => assert_true(false)
  }
}

///|
test "IcpSolver backward Mul contraction narrows positive factor" {
  let box = @icp.ReasonedBox::new()
  let one = @moonnum.Fraction::of_int(1N)
  let two = @moonnum.Fraction::of_int(2N)
  let ten = @moonnum.Fraction::of_int(10N)
  let six = @moonnum.Fraction::of_int(6N)
  assert_true(box.tighten("x", { lo: one, hi: ten, }, 1))
  assert_true(box.tighten("y", { lo: two, hi: ten, }, 2))
  let solver = @icp.IcpSolver::new()
  solver.add_constraint(3, Mul(Var("x"), Var("y")), six)
  match solver.propagate(box) {
    Contracted => {
      guard box.get("x") is Some(ix) else {
        assert_true(false)
        return
      }
      assert_true(ix.hi <= @moonnum.Fraction::of_int(3N))
    }
    Conflict(_) => assert_true(false)
  }
}
