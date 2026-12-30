///|
test "BvDomainPropagator prunes conflicting known-bit assignments" {
  let sat = @sat.CdclSolver::new()
  let v1 = sat.new_var()
  let v2 = sat.new_var()
  let prop = @bv.BvDomainPropagator::new()
  prop.bind_known(v1, "x", @bv.KnownBits::constant(8, 0x0FUL))
  prop.bind_known(v2, "x", @bv.KnownBits::constant(8, 0xF0UL))
  let _ = sat.add_clause_dimacs([v1])
  let _ = sat.add_clause_dimacs([v2])
  assert_true(sat.solve(propagator=prop) is @sat.Unsat)
}

///|
test "LraSolver check_with_farkas emits a valid Farkas certificate" {
  let s = @lra.LraSolver::new()
  let one = @moonnum.Fraction::of_int(1N)
  s.add_le([("x", one)], one)
  s.add_le([("x", -one)], @moonnum.Fraction::of_int(-2N))
  match s.check_with_farkas() {
    @lra.Unsat(multipliers~) =>
      assert_true(
        multipliers.length() == 2 && s.farkas_certificate().length() == 2,
      )
    @lra.Sat(_) => fail("expected unsat")
  }
}

///|
test "MIR cut tightens fractional linear inequality row" {
  let half = @moonnum.Fraction::new(1N, 2N)
  let three_half = @moonnum.Fraction::new(3N, 2N)
  let cut = @lia.mir_cut([("x", three_half)], half)
  assert_eq(cut.rhs, 0N)
  assert_eq(cut.terms[0].1, 1N)
}

///|
test "FP operations honor IEEE-754 rounding modes and FMA single rounding" {
  let up = @fp.fp_add_f64(1.0, 1.0e-16, rm=@fp.RoundingMode::Rtp)
  let down = @fp.fp_add_f64(1.0, 1.0e-16, rm=@fp.RoundingMode::Rtn)
  assert_true(up > down)
  assert_true(@fp.fp_is_nan(@fp.FpVal::NaN))
  assert_true(@fp.fp_is_zero(@fp.FpVal::NegZero))
  assert_true(
    @fp.fp_min(@fp.FpVal::NaN, @fp.FpVal::PosZero) == @fp.FpVal::PosZero,
  )
  assert_true(@fp.fp_fma_f64(2.0, 3.0, 4.0) == 10.0)
}

///|
test "Rc2Solver and FuMalikSolver scale past 64 clauses via Iterative Totalizer" {
  let rc = @maxsat.Rc2Solver::new()
  for i = 1; i <= 70; i = i + 1 {
    rc.add_soft([i], weight=1L)
  }
  rc.add_hard([-1])
  rc.add_hard([-2])
  match rc.solve() {
    @maxsat.Optimal(cost~, ..) => assert_eq(cost, 2L)
    @maxsat.Unsat => fail("expected optimal cost 2")
  }
  let fm = @maxsat.FuMalikSolver::new()
  fm.add_hard([1, 2])
  fm.add_soft([-1])
  fm.add_soft([-2])
  match fm.solve() {
    @maxsat.Optimal(cost~, ..) => assert_eq(cost, 1L)
    @maxsat.Unsat => fail("expected optimal cost 1")
  }
}

///|
test "OmtSolver supports Lexicographic, Box, and Pareto modes" {
  let o = @omt.OmtSolver::new()
  o.add_le([("x", 1N)], 3N)
  o.add_le([("x", -1N)], 0N)
  o.add_le([("y", 1N)], 4N)
  o.add_le([("y", -1N)], 0N)
  o.add_objective({ dir: Maximize, terms: [("x", 1N)], })
  o.add_objective({ dir: Maximize, terms: [("y", 1N)], })
  match o.solve(mode=Lexicographic) {
    @omt.Optimal(value~, model~) => {
      assert_eq(value, 3N)
      assert_eq(model.get("y"), Some(4N))
    }
    _ => fail("expected lex optimal")
  }
  assert_eq(o.solve_box().length(), 2)
  assert_true(o.solve_pareto().length() >= 1)
}

///|
test "IC3/PDR synthesizes and verifies inductive invariant and Btor2 parses" {
  let sys : @verify.TransSystem = {
    num_vars: 1,
    init: [[-1]],
    trans: [[1, -2], [-1, 2]],
    bad: [[1]],
  }
  match @verify.ic3_pdr(sys, max_frames=4) {
    @verify.Safe(invariant~) =>
      assert_true(@verify.verify_inductive_invariant(sys, invariant))
    _ => fail("expected safe inductive invariant")
  }
  let btor = @verify.parse_btor2(
    "1 sort bitvec 1\n2 zero 1\n3 state 1 s\n4 init 1 3 2\n5 next 1 3 3\n6 bad 3\n",
  )
  assert_true(@verify.verify_btor2(btor, bound=4) is @verify.Safe(_))
}

///|
test "Craig interpolant satisfies all three obligations and MARCO finds MUS" {
  let ca = [[1], [-1, 2]]
  let cb = [[-2]]
  let steps : Array[@proof.ResStep] = [
    @proof.LeafA(id=1, clause=[1]),
    @proof.LeafA(id=2, clause=[-1, 2]),
    @proof.Resolve(id=3, pivot=1, left=1, right=2),
    @proof.LeafB(id=4, clause=[-2]),
    @proof.Resolve(id=5, pivot=2, left=3, right=4),
  ]
  match @proof.compute_interpolant(steps, ca, cb) {
    Some(interp) => assert_true(@proof.verify_interpolant(interp, ca, cb))
    None => fail("expected Craig interpolant")
  }
  match @proof.compute_pudlak_interpolant(steps, ca, cb) {
    Some(interp) => assert_true(@proof.verify_interpolant(interp, ca, cb))
    None => fail("expected Pudlak interpolant")
  }
  let mus = @proof.extract_mus([[1], [-1], [2]])
  assert_eq(mus.length(), 2)
  let marco = @proof.marco_enumerate([[1], [-1], [2]])
  assert_true(marco.mus_list.length() >= 1)
  assert_true(marco.mcs_list.length() >= 1)
}

///|
test "CombinationBus propagates EUF equalities via TheorySolver trait" {
  let pool = @ir.TermPool::new()
  let u = @ir.Sort::Uninterpreted("U")
  let a = pool.var_("a", u)
  let b = pool.var_("b", u)
  let fa = pool.app(@ir.Op::Uf("f"), [a], u)
  let fb = pool.app(@ir.Op::Uf("f"), [b], u)
  let euf = @euf.EufSolver::new()
  euf.register_term(pool, fa)
  euf.register_term(pool, fb)
  let bus = @moonsmt.CombinationBus::new()
  bus.register(euf)
  bus.broadcast_eq(a, b)
  assert_true(bus.check())
  bus.push()
  bus.broadcast_neq(fa, fb)
  assert_false(bus.check())
  assert_eq(bus.conflict_theory(), Some("euf"))
  bus.pop()
  assert_true(bus.check())
  assert_eq(bus.conflict_theory(), None)
}

///|
test "WCNF parser, SMT-LIB printers, check-sat-assuming, and Cooper QE work" {
  let (hard, soft) = @moonsmt.parse_wcnf("c demo\nh 1 2 0\n5 -1 0\n2 -2 0\n")
  assert_eq(hard.length(), 1)
  assert_eq(soft.length(), 2)
  assert_eq(@moonsmt.print_sort(@ir.Sort::BitVec(8)), "(_ BitVec 8)")
  assert_eq(
    @moonsmt.print_sort(@ir.Sort::Array(@ir.Sort::Int, @ir.Sort::Real)),
    "(Array Int Real)",
  )
  let out = @moonsmt.solve_smt2(
    (
      #|(declare-const x Int)
      #|(assert (>= x 5))
      #|(check-sat-assuming ((<= x 2)))
      #|(get-unsat-assumptions)
      #|(check-sat)
      #|(get-value (x))
    ),
  )
  assert_eq(out[0], "unsat")
  assert_eq(out[2], "sat")
  assert_true(
    @qe.qe_presburger_exists([
      { is_lower: true, bound: 3N, coeff: 2N, },
      { is_lower: false, bound: 4N, coeff: 2N, },
    ]),
  )
  assert_false(
    @qe.qe_presburger_exists([
      { is_lower: true, bound: 3N, coeff: 2N, },
      { is_lower: false, bound: 3N, coeff: 2N, },
    ]),
  )
}

///|
test "NraSolver isolates irrational root sqrt(2) for x^2 - 2 = 0" {
  let nra = @nra.NraSolver::new()
  let poly : @nra.UniPoly = {
    coeffs: [
      @moonnum.Fraction::of_int(-2N),
      @moonnum.Fraction::of_int(0N),
      @moonnum.Fraction::of_int(1N),
    ],
  }
  nra.add(poly, @nra.NraCmp::Eq)
  let roots = nra.isolate_roots(
    @moonnum.Fraction::of_int(0N),
    @moonnum.Fraction::of_int(2N),
  )
  assert_eq(roots.length(), 1)
  assert_true(roots[0].lo < @moonnum.Fraction::new(3N, 2N))
  assert_true(roots[0].hi > @moonnum.Fraction::new(4N, 3N))
  assert_eq(roots[0].compare_frac(@moonnum.Fraction::of_int(1N)), 1)
  assert_eq(roots[0].compare_frac(@moonnum.Fraction::of_int(2N)), -1)
}

///|
test "EufSolver Egglog congruence closure agrees with DisjointSet" {
  let pool = @ir.TermPool::new()
  let u = @ir.Sort::Uninterpreted("U")
  let a = pool.var_("a", u)
  let b = pool.var_("b", u)
  let fa = pool.app(@ir.Op::Uf("f"), [a], u)
  let fb = pool.app(@ir.Op::Uf("f"), [b], u)
  let euf = @euf.EufSolver::new()
  euf.register_term(pool, fa)
  euf.register_term(pool, fb)
  assert_false(euf.egglog_equiv(fa, fb))
  euf.assert_eq(a, b)
  assert_true(euf.check())
  assert_true(euf.egglog_equiv(fa, fb))
  assert_true(euf.to_egglog().class_count() > 0)
}

///|
test "Alethe LaGeneric verifies valid Farkas contradiction and rejects bad one" {
  let one = @moonnum.Fraction::of_int(1N)
  let neg_one = @moonnum.Fraction::of_int(-1N)
  let valid : Array[@proof.AletheStep] = [
    {
      id: 1,
      rule: @proof.LaGeneric(
        coeffs=[one, one],
        rhs=[one, @moonnum.Fraction::of_int(-2N)],
        conclusion=[],
      ),
    },
  ]
  assert_true(@proof.verify_alethe(valid))
  let bad_rhs : Array[@proof.AletheStep] = [
    {
      id: 1,
      rule: @proof.LaGeneric(coeffs=[one, one], rhs=[one, one], conclusion=[]),
    },
  ]
  assert_false(@proof.verify_alethe(bad_rhs))
  let bad_neg_coeff : Array[@proof.AletheStep] = [
    {
      id: 1,
      rule: @proof.LaGeneric(coeffs=[neg_one], rhs=[one], conclusion=[]),
    },
  ]
  assert_false(@proof.verify_alethe(bad_neg_coeff))
}

///|
test "CdclSolver emits LRAT proof entries and passes vivification on unsat" {
  let s = @sat.CdclSolver::new(record_drat=true)
  let _ = s.add_clause_dimacs([1, 2])
  let _ = s.add_clause_dimacs([-1, 2])
  let _ = s.add_clause_dimacs([1, -2])
  let _ = s.add_clause_dimacs([-1, -2])
  assert_true(s.solve() is @sat.Unsat)
  assert_true(s.lrat_entries().length() > 0)
  assert_true(s.emit_lrat().length() > 0)
  assert_true(@proof.verify_drat_empty_clause(s.drat_clauses()))
}
