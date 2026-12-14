///|
pub using @ir {
  type Sort,
  type Value,
  type Op,
  type TermId,
  type TermNode,
  type TermPool,
  type WorkBudget,
  type SolverConfig,
  type SolverConfigPatch,
  type Model,
  type SolverResult,
  type SmtError,
  trait TheoryPropagator,
}

///|
pub using @smtlib {type SmtContext, parse_dimacs}

///|
/// Execute an SMT-LIB v2.6 script and return command results (`sat`/`unsat`/`unknown`).
pub fn solve_smt2(script : StringView) -> Array[String] raise SmtError {
  let ctx = SmtContext::new()
  ctx.eval_script(script)
}
