///|
test "solve_smt2 QF_LIA sat and unsat with push/pop" {
  let script =
    #|(set-logic QF_LIA)
    #|(declare-const x Int)
    #|(declare-const y Int)
    #|(assert (>= x 1))
    #|(assert (>= y 1))
    #|(assert (<= (+ x y) 5))
    #|(check-sat)
    #|(push 1)
    #|(assert (> x 10))
    #|(check-sat)
    #|(pop 1)
    #|(check-sat)
  let out = @moonsmt.solve_smt2(script)
  assert_eq(out, ["sat", "unsat", "sat"])
}

///|
test "solve_smt2 QF_LRA strict inequality" {
  let script =
    #|(set-logic QF_LRA)
    #|(declare-const a Real)
    #|(declare-const b Real)
    #|(assert (< a b))
    #|(assert (< b a))
    #|(check-sat)
  let out = @moonsmt.solve_smt2(script)
  assert_eq(out, ["unsat"])
}

///|
test "solve_smt2 QF_BV arithmetic and bit-blasting" {
  let script =
    #|(set-logic QF_BV)
    #|(declare-const x (_ BitVec 8))
    #|(declare-const y (_ BitVec 8))
    #|(assert (= (bvadd x y) #x0a))
    #|(assert (= x #x03))
    #|(check-sat)
  let out = @moonsmt.solve_smt2(script)
  assert_eq(out, ["sat"])
}

///|
test "solve_smt2 QF_UF congruence closure" {
  let script =
    #|(set-logic QF_UF)
    #|(declare-sort U 0)
    #|(declare-fun f (U) U)
    #|(declare-const a U)
    #|(declare-const b U)
    #|(assert (= a b))
    #|(assert (not (= (f a) (f b))))
    #|(check-sat)
  let out = @moonsmt.solve_smt2(script)
  assert_eq(out, ["unsat"])
}

///|
priv struct TestPropagator {
  mut conflict_once : Bool
}

///|
impl @moonsmt.TheoryPropagator for TestPropagator with fn name(_self) {
  "test-prop"
}

///|
impl @moonsmt.TheoryPropagator for TestPropagator with fn push(_self) {

}

///|
impl @moonsmt.TheoryPropagator for TestPropagator with fn pop(_self, _n) {

}

///|
impl @moonsmt.TheoryPropagator for TestPropagator with fn on_assign(_self, _lit) {
  []
}

///|
impl @moonsmt.TheoryPropagator for TestPropagator with fn check_final(self) {
  if self.conflict_once {
    None
  } else {
    self.conflict_once = true
    Some([[-1, -2]])
  }
}

///|
test "CDCL IPASIR-UP TheoryPropagator and DRAT empty clause" {
  let solver = @sat.CdclSolver::new(record_drat=true)
  solver.ensure_vars(2)
  let _ = solver.add_clause_dimacs([1, 2])
  let _ = solver.add_clause_dimacs([-1, 2])
  let _ = solver.add_clause_dimacs([1, -2])
  let _ = solver.add_clause_dimacs([-1, -2])
  let res = solver.solve()
  assert_true(res is @sat.Unsat)
  assert_true(@proof.verify_drat_empty_clause(solver.drat_clauses()))
  // Separate solver with IPASIR-UP propagator rejecting (1 && 2)
  let prop_solver = @sat.CdclSolver::new()
  prop_solver.ensure_vars(2)
  let _ = prop_solver.add_clause_dimacs([1])
  let _ = prop_solver.add_clause_dimacs([2])
  let prop : TestPropagator = { conflict_once: false, }
  let pres = prop_solver.solve(propagator=prop)
  assert_true(pres is @sat.Unsat)
}

///|
test "verify_farkas certificate validation" {
  let one = @moonnum.Fraction::of_int(1N)
  let neg_one = @moonnum.Fraction::of_int(-1N)
  let two = @moonnum.Fraction::of_int(2N)
  // x <= 1 and -x <= -2 => sum 0 <= -1 < 0 (UNSAT)
  let c1 : @lra.LinearConstraint = {
    terms: [("x", one)],
    rhs: one,
    strict: false,
  }
  let c2 : @lra.LinearConstraint = {
    terms: [("x", neg_one)],
    rhs: neg_one.mul(two),
    strict: false,
  }
  assert_true(@lra.verify_farkas([c1, c2], [one, one]))
  assert_false(@lra.verify_farkas([c1, c2], [one, two]))
}

///|
test "SMT-LIB define-fun and parallel let" {
  let script =
    #|(set-logic QF_LIA)
    #|(declare-const x Int)
    #|(declare-const y Int)
    #|(define-fun inc ((v Int)) Int (+ v 1))
    #|(assert (= (let ((x 10) (y x)) (+ x y)) 15))
    #|(assert (= (inc x) 6))
    #|(assert (= y 0))
    #|(check-sat)
  let out = @moonsmt.solve_smt2(script)
  assert_eq(out, ["sat"])
}

///|
test "ModelValidator rejects corrupted model" {
  let pool = @moonsmt.TermPool::new()
  let x = pool.var_("x", Int)
  let five = pool.int_lit(5N)
  let eq = pool.app(Eq, [x, five], Bool)
  let good = @moonsmt.Model::new()
  good.values["x"] = VInt(5N)
  assert_true(@proof.validate_model(pool, [eq], good))
  let bad = @moonsmt.Model::new()
  bad.values["x"] = VInt(4N)
  assert_false(@proof.validate_model(pool, [eq], bad))
}
