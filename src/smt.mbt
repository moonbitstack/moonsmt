///|
pub using @ir {
  type Sort,
  type Value,
  type Op,
  type TermId,
  type TermNode,
  type TermPool,
  type WorkBudget,
  type SolverLimits,
  type SolverLimitsPatch,
  type SolverConfig,
  type SolverConfigPatch,
  type Model,
  type SolverResult,
  type ErrorKind,
  type SmtError,
  trait TheoryPropagator,
  trait TheorySolver,
}

///|
pub using @smtlib {
  type SmtContext,
  type CombinationBus,
  parse_dimacs,
  parse_wcnf,
  solve_smt2,
  print_sort,
  print_term,
  print_value,
  print_model,
}
