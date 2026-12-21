///|
test "DtSolver injectivity, disjointness and occurs-check" {
  let s = @dt.DtSolver::new()
  s.assert_eq(
    Ctor(name="cons", args=[Var("x"), Var("xs")]),
    Ctor(name="cons", args=[
      Ctor(name="zero", args=[]),
      Ctor(name="nil", args=[]),
    ]),
  )
  s.assert_is(Var("x"), "zero")
  assert_true(s.check() is Sat)
  // Occurs-check: x = cons(zero, x) is Unsat
  let cyc = @dt.DtSolver::new()
  cyc.assert_eq(
    Var("x"),
    Ctor(name="cons", args=[Ctor(name="zero", args=[]), Var("x")]),
  )
  assert_true(cyc.check() is Unsat(_))
  // Disjoint constructors
  let clash = @dt.DtSolver::new()
  clash.assert_eq(
    Ctor(name="nil", args=[]),
    Ctor(name="cons", args=[Var("a"), Var("b")]),
  )
  assert_true(clash.check() is Unsat(_))
}
