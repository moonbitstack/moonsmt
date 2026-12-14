# moonsmt

Pure deterministic CDCL SAT, DPLL(T) SMT (`QF_UF`, `QF_LRA`, `QF_LIA`, `QF_BV`), IPASIR-UP `TheoryPropagator`, and independent `ModelValidator` / proof checker for MoonBit.

## Quick start

```moonbit
test "moonsmt quick start" {
  let out = @moonsmt.solve_smt2(
    "(set-logic QF_LIA)(declare-const x Int)(assert (>= x 3))(assert (<= x 5))(check-sat)",
  )
  assert_eq(out, ["sat"])
}
```

## Conformance

- **Z3 differential cross-check**: `scripts/check_z3_conformance.py` runs `QF_UF`, `QF_LRA`, `QF_LIA`, and `QF_BV` SMT-LIB v2.6 benchmarks against `z3` in CI with zero verdict divergence.
- **Independent verification**: `ModelValidator` checks satisfying assignments independently of the solver core, and `moon prove src/laws` proves incremental `push_pop_depth` and `budget_remaining` bounds against Z3.
