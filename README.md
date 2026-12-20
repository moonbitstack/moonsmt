<div align="center">

<img src="docs/assets/logo.svg" alt="moonsmt logo" width="104" height="104">

# moonsmt

**Deterministic SAT, SMT and proof checking for MoonBit.**

SMT-LIB v2.6 scripts, CDCL SAT with IPASIR-UP theory propagation, DPLL(T) over EUF,
difference logic, exact rationals, integers, bit-vectors and strings, and independent
model, DRAT and Farkas certificate checkers.

[Home](https://moonbitstack.github.io/moonsmt/) ·
[Guide](https://moonbitstack.github.io/moonsmt/guide.html) ·
[API](https://moonbitstack.github.io/moonsmt/api.html) ·
[mooncakes](https://mooncakes.io/docs/moonbitstack/moonsmt)

</div>

Install with

```
moon add moonbitstack/moonsmt
```

## Quick start

`solve_smt2` opens a fresh `SmtContext`, executes an SMT-LIB v2.6 script and returns
the command outputs:

```moonbit
test "moonsmt quick start" {
  let out = @moonsmt.solve_smt2(
    "(set-logic QF_LIA)(declare-const x Int)(assert (>= x 3))(assert (<= x 5))(check-sat)",
  )
  assert_eq(out, ["sat"])
}
```

The same result is available from a script with scopes, definitions and model output:

```moonbit
test "moonsmt incremental script" {
  let script =
    #|(set-logic QF_LIA)
    #|(declare-const x Int)
    #|(assert (>= x 1))
    #|(check-sat)
    #|(push 1)
    #|(assert (<= x 0))
    #|(check-sat)
    #|(pop 1)
    #|(check-sat)
  assert_eq(@moonsmt.solve_smt2(script), ["sat", "unsat", "sat"])
}
```

## Packages

The module ships twelve public packages. The root entry re-exports the shared types;
subpackages can be imported on their own.

<table>
<tr><th>Package</th><th>Role</th><th>Main calls</th></tr>
<tr><td><code>moonbitstack/moonsmt</code></td><td>root entry and re-exports</td><td><code>solve_smt2</code> <code>parse_dimacs</code> <code>SmtContext</code></td></tr>
<tr><td><code>moonbitstack/moonsmt/ir</code></td><td>hash-consed terms, sorts, budgets, propagator contract</td><td><code>TermPool</code> <code>Sort</code> <code>Op</code> <code>Model</code> <code>WorkBudget</code> <code>TheoryPropagator</code></td></tr>
<tr><td><code>moonbitstack/moonsmt/smtlib</code></td><td>SMT-LIB v2.6 and DIMACS front ends</td><td><code>SmtContext</code> <code>eval_script</code> <code>check_sat</code> <code>parse_dimacs</code></td></tr>
<tr><td><code>moonbitstack/moonsmt/sat</code></td><td>deterministic CDCL SAT</td><td><code>CdclSolver</code> <code>solve</code> <code>drat_clauses</code></td></tr>
<tr><td><code>moonbitstack/moonsmt/euf</code></td><td>congruence closure for uninterpreted functions</td><td><code>EufSolver</code> <code>register_term</code> <code>assert_eq</code> <code>check</code></td></tr>
<tr><td><code>moonbitstack/moonsmt/dl</code></td><td>difference logic and SCC clustering</td><td><code>DlSolver</code> <code>add_diff</code> <code>check</code> <code>dependency_sccs</code></td></tr>
<tr><td><code>moonbitstack/moonsmt/lra</code></td><td>exact rational simplex and Farkas checker</td><td><code>LraSolver</code> <code>add_le</code> <code>check</code> <code>verify_farkas</code></td></tr>
<tr><td><code>moonbitstack/moonsmt/lia</code></td><td>branch-and-bound integer arithmetic</td><td><code>LiaSolver</code> <code>add_le</code> <code>add_eq</code> <code>check</code></td></tr>
<tr><td><code>moonbitstack/moonsmt/bv</code></td><td>bit-blasting encoder and decoder</td><td><code>BvEncoder</code> <code>encode_bv</code> <code>encode_bool</code> <code>decode_bv</code></td></tr>
<tr><td><code>moonbitstack/moonsmt/str</code></td><td>string and regular-language constraints</td><td><code>StrSolver</code> <code>RegLan</code> <code>re_matches</code></td></tr>
<tr><td><code>moonbitstack/moonsmt/proof</code></td><td>independent model and proof checking</td><td><code>eval_term</code> <code>validate_model</code> <code>verify_drat_empty_clause</code></td></tr>
<tr><td><code>moonbitstack/moonsmt/laws</code></td><td>formally proved status, depth and budget bounds</td><td><code>status_code</code> <code>push_pop_depth</code> <code>budget_remaining</code></td></tr>
</table>

## Terms, models and incremental contexts

Terms are interned in a hash-consed `TermPool`. A fresh `SmtContext` exposes the pool,
declares constants and checks the asserted formulas with DPLL(T):

```moonbit
test "moonsmt direct context" {
  let ctx = @moonsmt.SmtContext::new()
  let x = ctx.declare_const("x", @ir.Sort::Int)
  let three = ctx.pool.int_lit(3N)
  let lower = ctx.pool.app(@ir.Op::Ge, [x, three], @ir.Sort::Bool)
  ctx.assert_term(lower)
  match ctx.check_sat() {
    @ir.SolverResult::Sat(model) =>
      assert_true(model.get("x") == Some(@ir.Value::VInt(3N)))
    _ => fail("expected sat")
  }
}
```

`push` and `pop` save and restore both assertions and declarations. Every `Sat` verdict
has already passed `@proof.validate_model` on the original unsimplified assertions.

## Theory solvers

Exact rational arithmetic with a Farkas certificate:

```moonbit
test "moonsmt lra and farkas" {
  let one = @moonnum.Fraction::of_int(1N)
  let neg_one = @moonnum.Fraction::of_int(-1N)
  let two = @moonnum.Fraction::of_int(2N)
  let neg_two = @moonnum.Fraction::of_int(-2N)
  let solver = @lra.LraSolver::new()
  solver.add_le([("x", one)], two)
  assert_true(solver.check() is Some(_))
  let c1 : @lra.LinearConstraint = {
    terms: [("x", one)],
    rhs: one,
    strict: false,
  }
  let c2 : @lra.LinearConstraint = {
    terms: [("x", neg_one)],
    rhs: neg_two,
    strict: false,
  }
  assert_true(@lra.verify_farkas([c1, c2], [one, one]))
  assert_false(@lra.verify_farkas([c1, c2], [one, two]))
}
```

Bit-vectors are lowered to a CDCL solver and decoded back to concrete words:

```moonbit
test "moonsmt bitvectors" {
  let sat = @sat.CdclSolver::new()
  let encoder = @bv.BvEncoder::new(sat)
  let pool = @ir.TermPool::new()
  let bv8 = @ir.Sort::BitVec(8)
  let x = pool.var_("x", bv8)
  let sum = pool.app(@ir.Op::BvAdd, [x, pool.bv_lit(8, 7UL)], bv8)
  let target = pool.app(
    @ir.Op::Eq,
    [sum, pool.bv_lit(8, 10UL)],
    @ir.Sort::Bool,
  )
  assert_true(sat.add_clause_dimacs([encoder.encode_bool(pool, target)]))
  match sat.solve() {
    @sat.Sat(model) =>
      assert_true(encoder.decode_bv(x, model) == Some((8, 3UL)))
    _ => fail("expected sat")
  }
}
```

## Certificates and independent checks

A CDCL refutation can record a DRAT trace whose empty clause is checked independently:

```moonbit
test "moonsmt drat refutation" {
  let solver = @sat.CdclSolver::new(record_drat=true)
  solver.ensure_vars(2)
  let _ = solver.add_clause_dimacs([1, 2])
  let _ = solver.add_clause_dimacs([-1, 2])
  let _ = solver.add_clause_dimacs([1, -2])
  let _ = solver.add_clause_dimacs([-1, -2])
  assert_true(solver.solve() is @sat.Unsat)
  assert_true(@proof.verify_drat_empty_clause(solver.drat_clauses()))
}
```

`@proof.validate_model` evaluates every original assertion under a candidate model;
`@proof.verify_drat_empty_clause` scans a trace for the empty clause; and
`@lra.verify_farkas` recomputes the exact linear combination. A budget exhaustion is
reported as `Unknown(reason)` rather than guessed.

## Determinism and budgets

`WorkBudget` charges propagation steps. `SolverConfig` pins the step cap, seed, random
branching probability and phase-saving policy:

```moonbit
test "moonsmt solver config" {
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
  let budget = merged.budget()
  assert_true(budget.consume(steps=64))
  assert_false(budget.consume())
}
```

## Examples

Each example under `src/examples/` runs with `moon run`:

| Example | Topic |
|:--|:--|
| `src/examples/01_bv` | bit-vector arithmetic lowered to SAT |
| `src/examples/02_lia` | integer linear bounds with `QF_LIA` |
| `src/examples/03_euf` | uninterpreted-function congruence clash |
| `src/examples/04_lra_farkas` | rational simplex and Farkas certificate |
| `src/examples/05_incremental_push_pop` | scoped assertions with `push`/`pop` |
| `src/examples/06_propagator_and_proof` | IPASIR-UP `TheoryPropagator`, DRAT and model validation |

## Documentation

- [Home](https://moonbitstack.github.io/moonsmt/) — overview and live grader
- [Guide](https://moonbitstack.github.io/moonsmt/guide.html) — progressive tour with runnable snippets
- [API reference](https://moonbitstack.github.io/moonsmt/api.html) — every public type, function, method and trait
- [Live proof desk](https://moonbitstack.github.io/moonsmt/demo.html) — edit SMT-LIB scripts in the browser

## Conformance

CI verifies all targets on `ubuntu-26.04`, `macos-26`, and `windows-2025`, and runs a parallel `conformance` job covering `moon prove src/laws` formal invariants, `scripts/check_z3_conformance.py`.

## License

Apache-2.0.
