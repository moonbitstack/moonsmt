# moonsmt

Pure deterministic CDCL SAT, DPLL(T) SMT (`QF_UF`, `QF_LRA`, `QF_LIA`, `QF_BV`), IPASIR-UP `TheoryPropagator`, and independent `ModelValidator` / proof checker for MoonBit.

## Subpackages

| Package | Role |
|:--|:--|
| `moonbitstack/moonsmt` | Top-level `solve_smt2` entry and re-exports (`SmtContext`, `TermPool`, `TheoryPropagator`, `WorkBudget`) |
| `moonbitstack/moonsmt/ir` | Hash-consed `TermPool`, `Sort`, `Op`, `Model`, `WorkBudget`, and `TheoryPropagator` trait |
| `moonbitstack/moonsmt/sat` | Deterministic CDCL SAT solver with `push`/`pop`, assumptions, `WorkBudget`, and DRAT recording |
| `moonbitstack/moonsmt/euf` | Congruence closure (`QF_UF`) backed by `moonstl/tree.DisjointSet` |
| `moonbitstack/moonsmt/dl` | Difference logic (`QF_IDL` / `QF_RDL`) & SCC clustering via `moongraph` |
| `moonbitstack/moonsmt/lra` | Exact rational simplex (`QF_LRA`) and `verify_farkas` certificate checker |
| `moonbitstack/moonsmt/lia` | Branch-and-bound / Gomory-cut integer arithmetic (`QF_LIA`) |
| `moonbitstack/moonsmt/bv` | Bit-blasting bit-vector encoder (`QF_BV`) |
| `moonbitstack/moonsmt/str` | String & regular-language solver (`QF_S`) via `moonregex` + `moonucd` |
| `moonbitstack/moonsmt/proof` | Independent `validate_model` evaluator and `verify_drat_empty_clause` checker |
| `moonbitstack/moonsmt/smtlib` | SMT-LIB v2.6 & DIMACS `@moonpsec` frontends + incremental `SmtContext` |

## Quick start

```moonbit
test "moonsmt quick start" {
  let out = @moonsmt.solve_smt2(
    "(set-logic QF_LIA)(declare-const x Int)(assert (>= x 3))(assert (<= x 5))(check-sat)",
  )
  assert_eq(out, ["sat"])
}
```

## Examples

| Example | Topic |
|:--|:--|
| `src/examples/01_bv` | Bit-vector `QF_BV` solving |
| `src/examples/02_lia` | Linear integer arithmetic `QF_LIA` solving |
| `src/examples/03_euf` | Uninterpreted functions & congruence `QF_UF` |
| `src/examples/04_lra_farkas` | Exact rational `LraSolver` and `verify_farkas` |
| `src/examples/05_incremental_push_pop` | Incremental `SmtContext` `push`/`pop` with `WorkBudget` |
| `src/examples/06_propagator_and_proof` | Custom `TheoryPropagator`, DRAT, and `validate_model` |

## Conformance

- **Z3 differential cross-check**: `scripts/check_z3_conformance.py` runs `QF_UF`, `QF_LRA`, `QF_LIA`, and `QF_BV` SMT-LIB v2.6 benchmarks against `z3` in CI with zero verdict divergence.
- **Independent verification**: `ModelValidator` checks satisfying assignments independently of the solver core, and `moon prove src/laws` proves incremental `push_pop_depth` and `budget_remaining` bounds against Z3.
