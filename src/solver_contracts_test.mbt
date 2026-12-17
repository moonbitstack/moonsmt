///|
test "SMT-LIB get-model returns a witness for QF_LIA" {
  let script =
    #|(set-logic QF_LIA)
    #|(declare-const x Int)
    #|(declare-const y Int)
    #|(assert (= x 3))
    #|(assert (= (+ x y) 7))
    #|(check-sat)
    #|(get-model)
  let out = @moonsmt.solve_smt2(script)
  assert_true(out.length() == 2)
  assert_eq(out[0], "sat")
  assert_true(out[1].contains("x 3"))
  assert_true(out[1].contains("y 4"))
}

///|
test "DIMACS parser and SAT core with assumptions and scoped clauses" {
  let (vars, clauses) = @moonsmt.parse_dimacs(
    "c sample\np cnf 2 2\n1 -2 0\n-1 2 0\n",
  )
  assert_eq(vars, 2)
  assert_eq(clauses, [[1, -2], [-1, 2]])
  let solver = @sat.CdclSolver::new()
  solver.ensure_vars(2)
  let _ = solver.add_clause_dimacs([1, 2])
  assert_true(solver.solve(assumptions=[-1, -2]) is @sat.Unsat)
  solver.push()
  let _ = solver.add_clause_dimacs([-1])
  assert_true(solver.solve(assumptions=[1]) is @sat.Unsat)
  solver.pop()
  assert_true(solver.solve() is @sat.Sat(_))
}

///|
test "EUF congruence closure derives conflicts from equal arguments" {
  let pool = @ir.TermPool::new()
  let u = @ir.Sort::Uninterpreted("U")
  let a = pool.var_("a", u)
  let b = pool.var_("b", u)
  let fa = pool.app(@ir.Op::Uf("f"), [a], u)
  let fb = pool.app(@ir.Op::Uf("f"), [b], u)
  let euf = @euf.EufSolver::new()
  euf.register_term(pool, fa)
  euf.register_term(pool, fb)
  euf.assert_eq(a, b)
  assert_true(euf.check())
  euf.assert_neq(fa, fb)
  assert_false(euf.check())
  assert_true(euf.conflict_reason() is Some(_))
}

///|
test "LIA branch-and-bound finds integer values and rejects infeasible bounds" {
  let feasible = @lia.LiaSolver::new()
  feasible.add_eq([("x", 1N)], 3N)
  feasible.add_le([("y", 1N)], 5N)
  match feasible.check() {
    Some(model) => {
      assert_true(model.get("x") == Some(3N))
      let y = model.get("y").unwrap_or(0N)
      assert_true(y >= 0N && y <= 5N)
    }
    None => fail("expected an integer model")
  }
  let infeasible = @lia.LiaSolver::new()
  infeasible.add_le([("x", 1N)], 1N)
  infeasible.add_le([("x", -1N)], -2N)
  assert_true(infeasible.check() is None)
}

///|
test "difference logic detects negative cycles and solves feasible bounds" {
  let sat = @dl.DlSolver::new()
  sat.add_diff("x", "y", 2.0)
  sat.add_diff("y", "z", 1.0)
  assert_true(sat.check() is @dl.DlResult::Sat(_))
  let bad = @dl.DlSolver::new()
  bad.add_lower("x", 3.0)
  bad.add_upper("x", 2.0)
  assert_true(bad.check() is @dl.DlResult::NegativeCycle(_))
}

///|
test "bit-vector encoder blasts and decodes concrete words" {
  let sat = @sat.CdclSolver::new()
  let encoder = @bv.BvEncoder::new(sat)
  let pool = @ir.TermPool::new()
  let bv8 = @ir.Sort::BitVec(8)
  let x = pool.var_("x", bv8)
  let y = pool.var_("y", bv8)
  let sum = pool.app(@ir.Op::BvAdd, [x, y], bv8)
  let sum_eq = pool.app(@ir.Op::Eq, [sum, pool.bv_lit(8, 10UL)], @ir.Sort::Bool)
  let x_eq = pool.app(@ir.Op::Eq, [x, pool.bv_lit(8, 3UL)], @ir.Sort::Bool)
  assert_true(sat.add_clause_dimacs([encoder.encode_bool(pool, sum_eq)]))
  assert_true(sat.add_clause_dimacs([encoder.encode_bool(pool, x_eq)]))
  match sat.solve() {
    @sat.Sat(bits) => {
      assert_true(encoder.decode_bv(x, bits) == Some((8, 3UL)))
      assert_true(encoder.decode_bv(y, bits) == Some((8, 7UL)))
    }
    _ => fail("expected a bit-vector model")
  }
}

///|
test "string solver synthesizes a witness satisfying length and prefix bounds" {
  let solver = @str.StrSolver::new()
  solver.add_var("s")
  solver.assert_len_eq("s", 2)
  solver.assert_prefixof("mo", "s")
  solver.assert_in_re("s", @str.RegLan::ReAll)
  match solver.check() {
    Some(model) =>
      match model.get("s") {
        Some(word) => {
          assert_eq(word.length(), 2)
          assert_true(word.has_prefix("mo"))
        }
        None => fail("expected a synthesized string")
      }
    None => fail("expected a string model")
  }
}

///|
test "model validator rejects a tampered assignment" {
  let pool = @ir.TermPool::new()
  let a = pool.var_("a", @ir.Sort::Bool)
  let b = pool.var_("b", @ir.Sort::Bool)
  let formula = pool.app(@ir.Op::And, [a, b], @ir.Sort::Bool)
  let model = @ir.Model::new()
  model.values["a"] = @ir.Value::VBool(true)
  model.values["b"] = @ir.Value::VBool(false)
  assert_false(@proof.validate_model(pool, [formula], model))
  model.values["b"] = @ir.Value::VBool(true)
  assert_true(@proof.validate_model(pool, [formula], model))
}

///|
test "Farkas verifier rejects a wrong multiplier and strict LRA is infeasible" {
  let c1 : @lra.LinearConstraint = {
    terms: [("x", @moonnum.Fraction::of_int(1N))],
    rhs: @moonnum.Fraction::of_int(1N),
    strict: false,
  }
  let c2 : @lra.LinearConstraint = {
    terms: [("x", @moonnum.Fraction::of_int(-1N))],
    rhs: @moonnum.Fraction::of_int(-2N),
    strict: false,
  }
  let one = @moonnum.Fraction::of_int(1N)
  assert_true(@lra.verify_farkas([c1, c2], [one, one]))
  assert_false(
    @lra.verify_farkas([c1, c2], [one, @moonnum.Fraction::of_int(2N)]),
  )
  let solver = @lra.LraSolver::new()
  solver.add_le([("x", one)], one, strict=true)
  solver.add_le(
    [("x", @moonnum.Fraction::of_int(-1N))],
    @moonnum.Fraction::of_int(-1N),
  )
  assert_true(solver.check() is None)
}

///|
test "work budget and solver config patches stay deterministic" {
  let budget = @ir.WorkBudget::new(max_steps=5)
  assert_true(budget.consume(steps=5))
  assert_false(budget.consume())
  let base = @ir.SolverConfig::default()
  let patch : @ir.SolverConfigPatch = {
    max_steps: Some(64),
    seed: Some(7UL),
    random_branch_prob: None,
    phase_saving: Some(false),
  }
  let merged = base.merge(patch)
  assert_eq(merged.max_steps, 64)
  assert_eq(merged.seed, 7UL)
  assert_false(merged.phase_saving)
}

///|
test "SmtContext incremental push/pop restores satisfiability" {
  let ctx = @moonsmt.SmtContext::new()
  let x = ctx.declare_const("x", @ir.Sort::Int)
  let five = ctx.pool.int_lit(5N)
  ctx.assert_term(ctx.pool.app(@ir.Op::Ge, [x, five], @ir.Sort::Bool))
  assert_true(ctx.check_sat() is @ir.SolverResult::Sat(_))
  ctx.push()
  let zero = ctx.pool.int_lit(0N)
  ctx.assert_term(ctx.pool.app(@ir.Op::Le, [x, zero], @ir.Sort::Bool))
  assert_true(ctx.check_sat() is @ir.SolverResult::Unsat)
  ctx.pop()
  assert_true(ctx.check_sat() is @ir.SolverResult::Sat(_))
}
