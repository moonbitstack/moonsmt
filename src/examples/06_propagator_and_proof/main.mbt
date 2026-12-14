///|
/// Custom IPASIR-UP theory propagator forbidding both v1 and v2 being true together.
priv struct MutexPropagator {
  v1 : Int32
  v2 : Int32
  mut conflict_sent : Bool
}

///|
impl @ir.TheoryPropagator for MutexPropagator with fn name(_self) {
  "mutex"
}

///|
impl @ir.TheoryPropagator for MutexPropagator with fn push(_self) {
  ()
}

///|
impl @ir.TheoryPropagator for MutexPropagator with fn pop(_self, _count) {
  ()
}

///|
impl @ir.TheoryPropagator for MutexPropagator with fn on_assign(_self, _lit) {
  []
}

///|
impl @ir.TheoryPropagator for MutexPropagator with fn check_final(self) {
  if self.conflict_sent {
    None
  } else {
    self.conflict_sent = true
    Some([[-self.v1, -self.v2]])
  }
}

///|
fn main {
  // 1. CDCL + DRAT empty clause proof
  let drat_solver = @sat.CdclSolver::new(record_drat=true)
  drat_solver.ensure_vars(2)
  ignore(drat_solver.add_clause_dimacs([1, 2]))
  ignore(drat_solver.add_clause_dimacs([-1, 2]))
  ignore(drat_solver.add_clause_dimacs([1, -2]))
  ignore(drat_solver.add_clause_dimacs([-1, -2]))
  let drat_res = drat_solver.solve()
  let drat_ok = @proof.verify_drat_empty_clause(drat_solver.drat_clauses())

  // 2. IPASIR-UP TheoryPropagator rejecting (1 && 2)
  let sat = @sat.CdclSolver::new()
  sat.ensure_vars(2)
  ignore(sat.add_clause_dimacs([1]))
  ignore(sat.add_clause_dimacs([2]))
  let prop : MutexPropagator = { v1: 1, v2: 2, conflict_sent: false, }
  let prop_res = sat.solve(propagator=prop)

  // 3. Independent model validation on TermPool
  let pool = @ir.TermPool::new()
  let a = pool.var_("a", @ir.Sort::Bool)
  let b = pool.var_("b", @ir.Sort::Bool)
  let c = pool.app(
    @ir.Op::And,
    [a, pool.app(@ir.Op::Not, [b], @ir.Sort::Bool)],
    @ir.Sort::Bool,
  )
  let model = @ir.Model::new()
  model.values["a"] = @ir.Value::VBool(true)
  model.values["b"] = @ir.Value::VBool(false)
  let valid = @proof.validate_model(pool, [c], model)
  println(
    "moonsmt 06_propagator_and_proof: prop_unsat=\{prop_res is @sat.SatResult::Unsat} drat=\{drat_res is @sat.SatResult::Unsat && drat_ok} model_valid=\{valid}",
  )
}
