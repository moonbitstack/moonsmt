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

///|
test "SolverConfig::merge with moonknob Wins and OnClash" {
  let base = @moonsmt.SolverConfig::default()
  let patch : @moonsmt.SolverConfigPatch = {
    ..@moonsmt.SolverConfigPatch::empty(),
    max_steps: Some(420),
    seed: Some(99UL),
  }
  let extra = base.merge(patch, wins=Extra)
  assert_eq(extra.max_steps, 420)
  assert_eq(extra.seed, 99UL)
  let kept = base.merge(patch, wins=Base)
  assert_eq(kept.max_steps, 100_000)
  let handled = base.merge(
    patch,
    on_clash=Handle(c => { ..c.merged, max_steps: 777, }),
  )
  assert_eq(handled.max_steps, 777)
}

///|
test "CdclSolver seeded solving and parse_dimacs round-trip" {
  let cnf =
    #|c sample DIMACS
    #|p cnf 3 3
    #|1 2 0
    #|-1 3 0
    #|-2 -3 0
  let (nvars, clauses) = @moonsmt.parse_dimacs(cnf)
  assert_eq(nvars, 3)
  assert_eq(clauses.length(), 3)
  let cfg : @moonsmt.SolverConfig = {
    ..@moonsmt.SolverConfig::default(),
    seed: 42UL,
    random_branch_prob: 0.2,
  }
  let s1 = @sat.CdclSolver::from_config(cfg)
  let s2 = @sat.CdclSolver::from_config(cfg)
  s1.ensure_vars(nvars)
  s2.ensure_vars(nvars)
  for c in clauses {
    assert_true(s1.add_clause_dimacs(c))
    assert_true(s2.add_clause_dimacs(c))
  }
  assert_eq(s1.solve(), s2.solve())
}

///|
test "solve_smt2 QF_S concat, regex, and ModelValidator" {
  let sat_script =
    #|(set-logic QF_S)
    #|(declare-const x String)
    #|(declare-const y String)
    #|(declare-const z String)
    #|(assert (= x "ab"))
    #|(assert (= y "cd"))
    #|(assert (= z (str.++ x y)))
    #|(assert (str.in_re z (re.+ (re.range "a" "z"))))
    #|(check-sat)
  assert_eq(@moonsmt.solve_smt2(sat_script), ["sat"])
  let unsat_script =
    #|(set-logic QF_S)
    #|(declare-const x String)
    #|(assert (= x "ab1"))
    #|(assert (str.in_re x (re.+ (re.range "a" "z"))))
    #|(check-sat)
  assert_eq(@moonsmt.solve_smt2(unsat_script), ["unsat"])
}

///|
test "moonpsec rejects unclosed S-expression" {
  let mut failed = false
  let _ = @moonsmt.solve_smt2("(set-logic QF_LIA") catch {
    @ir.ParseError(_) => {
      failed = true
      []
    }
    _ => []
  }
  assert_true(failed)
}

///|
test "EUF push/pop, ProofForest minimal conflict and E-matching" {
  let pool = @moonsmt.TermPool::new()
  let s = @moonsmt.Sort::Uninterpreted("U")
  let a = pool.var_("a", s)
  let b = pool.var_("b", s)
  let c = pool.var_("c", s)
  let fa = pool.app(@moonsmt.Op::Uf("f"), [a], s)
  let fc = pool.app(@moonsmt.Op::Uf("f"), [c], s)
  let euf = @euf.EufSolver::new()
  euf.register_term(pool, fa)
  euf.register_term(pool, fc)
  euf.assert_eq(a, b)
  euf.push()
  euf.assert_eq(b, c)
  euf.assert_neq(fa, fc)
  assert_false(euf.check())
  assert_true(euf.minimal_conflict().length() > 0)
  euf.pop()
  assert_true(euf.check())
  let inst = euf.ematch_instances({ fn_name: "f", var_args: ["x"], })
  assert_eq(inst.length(), 2)
}

///|
test "LIA Diophantine GCD screening and HNF" {
  // 2x + 4y = 3 is integer infeasible
  assert_false(@lia.diophantine_feasible([("x", 2N), ("y", 4N)], 3N))
  let lia = @lia.LiaSolver::new()
  lia.add_eq([("x", 2N), ("y", 4N)], 3N)
  assert_true(lia.check() is None)
  let h = @lia.hnf([[2N, 4N], [6N, 8N]])
  assert_eq(h[0][0], 2N)
  assert_eq(h[1][0], 0N)
}

///|
test "BV simplify, SpaceEstimator, and udiv/sdiv SMT-LIB" {
  let pool = @moonsmt.TermPool::new()
  let x = pool.var_("x", BitVec(8))
  let z = @bv.simplify_bv(pool, pool.app(BvXor, [x, x], BitVec(8)))
  assert_true(pool.node(z) == @ir.TermNode::BvLit(width=8, val=0UL))
  let est = @bv.estimate_clauses(pool, pool.app(BvMul, [x, x], BitVec(64)))
  assert_true(est.prefer_lazy)
  let script =
    #|(set-logic QF_BV)
    #|(declare-const x (_ BitVec 8))
    #|(assert (= (bvudiv x #x02) #x04))
    #|(check-sat)
  assert_eq(@moonsmt.solve_smt2(script), ["sat"])
}

///|
test "Str Brzozowski derivative intersection/complement and word equation" {
  let alpha = @str.RegLan::RePlus(ReRange('a', 'z'))
  let not_cd = @str.RegLan::ReComp(ReStr("cd"))
  let inter = @str.RegLan::ReInter([alpha, not_cd])
  assert_true(@str.re_matches(inter, "ab"))
  assert_false(@str.re_matches(inter, "cd"))
  assert_false(@str.re_matches(inter, "12"))
  assert_false(@str.re_is_empty(inter))
  let lits : Map[String, String] = Map([("c", "ab")])
  guard @str.solve_word_eq(["x", "y"], ["c"], lits) is Some(ans) else {
    assert_true(false)
    return
  }
  assert_eq(ans.get("x").unwrap_or("") + ans.get("y").unwrap_or(""), "ab")
}

///|
test "Proof checkers: LRAT, Alethe, Positivstellensatz SOS, and unsat core" {
  // Unsat: (1), (-1) => empty clause with hints [1, 2]
  assert_true(
    @proof.verify_lrat([[1], [-1]], [Add(id=3, clause=[], hints=[1, 2])]),
  )
  assert_false(
    @proof.verify_lrat([[1], [2]], [Add(id=3, clause=[], hints=[1, 2])]),
  )
  assert_true(
    @proof.verify_alethe([
      { id: 1, rule: Assume(clause=[1]), },
      { id: 2, rule: Assume(clause=[-1]), },
      { id: 3, rule: Resolution(p1=1, p2=2, pivot=1, conclusion=[]), },
    ]),
  )
  // x^2 + (-x^2 - 1) == -1
  let one = @moonnum.Fraction::of_int(1N)
  let neg_one = @moonnum.Fraction::of_int(-1N)
  assert_true(
    @proof.verify_sos_cert({
      weights: [one],
      squares: [{ terms: [("x", one)], }],
      residual: { terms: [("x*x", neg_one), ("", neg_one)], },
    }),
  )
  let ctx = @moonsmt.SmtContext::new()
  let out = ctx.eval_script(
    (
      #|(set-logic QF_LIA)
      #|(declare-const x Int)
      #|(assert (! (>= x 5) :named lo))
      #|(assert (! (<= x 2) :named hi))
      #|(check-sat)
      #|(get-unsat-core)
      #|(get-proof)
    ),
  )
  assert_eq(out[0], "unsat")
  assert_eq(out[1], "(lo hi)")
  assert_true(out[2].has_prefix("(proof"))
}
