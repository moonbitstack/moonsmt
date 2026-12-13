---
name: moonsmt
description: "Solve SAT, SMT-LIB v2.6 (QF_UF, QF_LRA, QF_LIA, QF_BV), and incremental push/pop constraints deterministically in MoonBit with moonbitstack/moonsmt."
---

# moonsmt

```bash
moon add moonbitstack/moonsmt
```

Pure deterministic CDCL SAT and DPLL(T) SMT solver (`QF_UF`, `QF_LRA`, `QF_LIA`, `QF_BV`) with IPASIR-UP `TheoryPropagator`, independent `ModelValidator`, and formal solver invariants (`moon prove src/laws`).

## Solving SMT-LIB v2.6 scripts

```moonbit
test "moonsmt smt2" {
  let res = @moonsmt.solve_smt2(
    "(set-logic QF_BV)(declare-const x (_ BitVec 8))(assert (= (bvadd x #x01) #x05))(check-sat)",
  )
  assert_eq(res, ["sat"])
}
```

## Linear integer arithmetic & congruence closure

```moonbit
test "moonsmt qf_uf unsat" {
  let res = @moonsmt.solve_smt2(
    "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (U) U)(declare-const a U)(declare-const b U)(assert (= a b))(assert (not (= (f a) (f b))))(check-sat)",
  )
  assert_eq(res, ["unsat"])
}
```

## Formal solver invariants

`moonbitstack/moonsmt/laws` verifies incremental `push_pop_depth` non-negativity and `budget_remaining` bounds with `moon prove src/laws`.
