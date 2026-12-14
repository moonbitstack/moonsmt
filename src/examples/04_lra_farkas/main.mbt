///|
fn main {
  let sat_lra = @lra.LraSolver::new()
  let one = @moonnum.Fraction::of_int(1N)
  let two = @moonnum.Fraction::of_int(2N)
  let five = @moonnum.Fraction::of_int(5N)
  let neg_one = @moonnum.Fraction::of_int(-1N)
  // x + y <= 5, x >= 2 (-x <= -2), y >= 1 (-y <= -1)
  sat_lra.add_le([("x", one), ("y", one)], five)
  sat_lra.add_le([("x", neg_one)], -two)
  sat_lra.add_le([("y", neg_one)], -one)
  let model = sat_lra.check()

  // Farkas check: x <= 1 and -x <= -2 => coeffs [1, 1] witness 1 <= 0
  let unsat_cs : Array[@lra.LinearConstraint] = [
    { terms: [("x", one)], rhs: one, strict: false, },
    { terms: [("x", neg_one)], rhs: -two, strict: false, },
  ]
  let farkas_ok = @lra.verify_farkas(unsat_cs, [one, one])
  println(
    "moonsmt 04_lra_farkas: sat=\{model is Some(_)} farkas_valid=\{farkas_ok}",
  )
}
