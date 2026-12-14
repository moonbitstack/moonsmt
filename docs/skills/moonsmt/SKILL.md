---
name: moonsmt
description: "Solve SAT/SMT constraints (QF_UF, QF_LRA, QF_LIA, QF_BV), plug in custom TheoryPropagators, and validate models/DRAT/Farkas proofs in MoonBit with moonbitstack/moonsmt."
---

# moonsmt

```bash
moon add moonbitstack/moonsmt
```

Pure deterministic CDCL SAT (`@sat`), DPLL(T) SMT (`@euf`, `@dl`, `@lra`, `@lia`, `@bv`, `@str`, `@smtlib`), IPASIR-UP `@ir.TheoryPropagator`, independent `@proof.validate_model` / DRAT / Farkas verification, and formal solver laws (`moon prove src/laws`).

## SMT-LIB v2.6 quick start

```moonbit
test "moonsmt smtlib" {
  let out = @moonsmt.solve_smt2(
    "(set-logic QF_LIA)(declare-const x Int)(assert (>= x 3))(assert (<= x 5))(check-sat)",
  )
  assert_eq(out, ["sat"])
}
```

## Incremental solving

```moonbit
test "moonsmt incremental" {
  let ctx = @moonsmt.SmtContext::new()
  let x = ctx.declare_const("x", @ir.Sort::Int)
  let five = ctx.pool.int_lit(5N)
  ctx.assert_term(ctx.pool.app(@ir.Op::Ge, [x, five], @ir.Sort::Bool))
  ctx.push()
  let three = ctx.pool.int_lit(3N)
  ctx.assert_term(ctx.pool.app(@ir.Op::Le, [x, three], @ir.Sort::Bool))
  assert_true(ctx.check_sat() is @ir.SolverResult::Unsat)
  ctx.pop()
  assert_true(ctx.check_sat() is @ir.SolverResult::Sat(_))
}
```

## Conformance

`scripts/check_z3_conformance.py` cross-checks `moonsmt` against Z3 on `QF_UF`, `QF_LRA`, `QF_LIA`, and `QF_BV` in CI, and `moon prove src/laws` formally verifies `push_pop_depth` and `budget_remaining`.
