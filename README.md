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
