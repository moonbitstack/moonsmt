///|
test "Sturm real root counting and NraSolver" {
  // p(x) = x^2 - 2 has 2 real roots in (-3, 3] and 1 in (0, 3]
  let p : @nra.UniPoly = {
    coeffs: [
      @moonnum.Fraction::of_int(-2N),
      @moonnum.Fraction::of_int(0N),
      @moonnum.Fraction::of_int(1N),
    ],
  }
  assert_eq(
    @nra.count_real_roots(
      p,
      @moonnum.Fraction::of_int(-3N),
      @moonnum.Fraction::of_int(3N),
    ),
    2,
  )
  assert_eq(
    @nra.count_real_roots(
      p,
      @moonnum.Fraction::of_int(0N),
      @moonnum.Fraction::of_int(3N),
    ),
    1,
  )
  let solver = @nra.NraSolver::new()
  solver.add(p, Lt)
  guard solver.check() is Some(x) else {
    assert_true(false)
    return
  }
  assert_true(p.eval(x) < @moonnum.Fraction::of_int(0N))
}

///|
test "NraSolver check_exact isolates irrational sqrt(2) root" {
  let p : @nra.UniPoly = {
    coeffs: [
      @moonnum.Fraction::of_int(-2N),
      @moonnum.Fraction::of_int(0N),
      @moonnum.Fraction::of_int(1N),
    ],
  }
  let solver = @nra.NraSolver::new()
  solver.add(p, Eq)
  guard solver.check_exact(
      lo=@moonnum.Fraction::of_int(0N),
      hi=@moonnum.Fraction::of_int(2N),
    )
    is Some(root) else {
    assert_true(false)
    return
  }
  assert_true(root.lo < @moonnum.Fraction::new(3N, 2N))
  assert_true(root.hi > @moonnum.Fraction::new(7N, 5N))
  assert_true(root.width() < @moonnum.Fraction::new(1N, 1000N))
}
