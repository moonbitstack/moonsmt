///|
test "NiaSolver solves quadratic integer equality and detects unsat" {
  // x * x == 9, x >= 0
  let s = @nia.NiaSolver::new()
  s.add({ terms: [{ coeff: 1N, vars: ["x", "x"], }], rhs: 9N, is_eq: true, })
  s.add({ terms: [{ coeff: -1N, vars: ["x"], }], rhs: 0N, is_eq: false, })
  guard s.check() is Some(sol) else {
    assert_true(false)
    return
  }
  assert_eq(sol.get("x"), Some(3N))
  // x * x == 2 has no integer solution
  let u = @nia.NiaSolver::new()
  u.add({ terms: [{ coeff: 1N, vars: ["x", "x"], }], rhs: 2N, is_eq: true, })
  assert_true(u.check() is None)
}
