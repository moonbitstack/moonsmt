///|
test "RegLan matching and Unicode category Nd" {
  let digits = @str.RePlus(@str.ReRange('0', '9'))
  assert_true(@str.re_matches(digits, "12345"))
  assert_false(@str.re_matches(digits, "12a45"))
  let nd = @str.RePlus(@str.ReCategory(@moonucd.Category::Nd))
  assert_true(@str.re_matches(nd, "42"))
  assert_false(@str.re_matches(nd, "abc"))
}

///|
test "moonucd helpers and SMT-LIB string code semantics" {
  assert_eq(@str.unicode_case_fold("Hello"), "hello")
  assert_true(@str.is_smt_digit("7"))
  assert_false(@str.is_smt_digit("12"))
  assert_eq(@str.str_to_code("A"), 65)
  assert_eq(@str.str_to_code("AB"), -1)
  assert_eq(@str.str_from_code(65), "A")
  assert_eq(@str.str_from_code(-1), "")
}

///|
test "StrSolver SAT and UNSAT" {
  let sat = @str.StrSolver::new()
  sat.assert_eq_lit("x", "foo")
  sat.assert_eq_lit("y", "bar")
  sat.assert_concat("z", ["x", "y"])
  sat.assert_in_re("z", @str.RePlus(@str.ReRange('a', 'z')))
  match sat.check() {
    Some(m) => assert_eq(m.get("z"), Some("foobar"))
    None => fail("expected SAT")
  }

  let unsat = @str.StrSolver::new()
  unsat.assert_eq_lit("x", "abc1")
  unsat.assert_in_re("x", @str.RePlus(@str.ReRange('a', 'z')))
  assert_true(unsat.check() is None)
}
