---
name: moonsmt
description: "Solve SAT, SMT-LIB v2.6 (QF_UF, QF_LRA, QF_LIA, QF_BV), and incremental push/pop constraints deterministically in MoonBit with moonbitstack/moonsmt."
---

# moonsmt

```bash
moon add moonbitstack/moonsmt
```

Pure deterministic CDCL SAT and DPLL(T) SMT solver with independent `ModelValidator`.

## Solving SMT-LIB v2.6 scripts

```moonbit
test "moonsmt smt2" {
  let res = @moonsmt.solve_smt2(
    "(set-logic QF_BV)(declare-const x (_ BitVec 8))(assert (= (bvadd x #x01) #x05))(check-sat)",
  )
  assert_eq(res, ["sat"])
}
```
