///|
fn is_status(text : String) -> Bool {
  text == "sat" || text == "unsat" || text == "unknown"
}

///|
fn verdict_of(outputs : Array[String]) -> String {
  let mut verdict = "none"
  for out in outputs {
    if is_status(out) {
      verdict = out
    }
  }
  verdict
}

///|
fn model_of(outputs : Array[String]) -> String? {
  let mut model : String? = None
  for out in outputs {
    if !is_status(out) {
      model = Some(out)
    }
  }
  model
}

///|
fn smt_error_text(err : @ir.SmtError) -> String {
  match err {
    @ir.InvalidSort(msg~) => "InvalidSort: " + msg
    @ir.ParseError(msg~) => "ParseError: " + msg
    @ir.BudgetExceeded(msg~) => "BudgetExceeded: " + msg
    @ir.ValidationFailed(msg~) => "ValidationFailed: " + msg
    @ir.SmtError::.. => "SmtError"
  }
}

///|
fn error_json(message : String, logic : String) -> Json {
  Json::object({
    "ok": Json::boolean(false),
    "logic": Json::string(logic),
    "outputs": Json::array([]),
    "verdict": Json::string("error"),
    "model": Json::null(),
    "error": Json::string(message),
  })
}

///|
/// Execute an SMT-LIB v2.6 script in a fresh `SmtContext` and return a JSON
/// report with the raw command outputs, final verdict, and model text.
#export_name("solve_smt2")
pub fn solve_smt2(script : String) -> String {
  let ctx = @smtlib.SmtContext::new()
  let outcome : Result[Array[String], @ir.SmtError] = Ok(
    ctx.eval_script(script[:]),
  ) catch {
    e => Err(e)
  }
  match outcome {
    Ok(outputs) => {
      let verdict = verdict_of(outputs)
      let model_json = match model_of(outputs) {
        Some(text) => Json::string(text)
        None => Json::null()
      }
      let raw : Array[Json] = []
      for out in outputs {
        raw.push(Json::string(out))
      }
      Json::object({
        "ok": Json::boolean(true),
        "logic": Json::string(ctx.logic()),
        "outputs": Json::array(raw),
        "verdict": Json::string(verdict),
        "model": model_json,
        "error": Json::null(),
      }).stringify()
    }
    Err(err) => error_json(smt_error_text(err), ctx.logic()).stringify()
  }
}

///|
/// Run the independent checkers on fixed inputs: a DRAT refutation, a Farkas
/// certificate, and direct `ModelValidator` acceptance and rejection.
#export_name("certificates")
pub fn certificates(_unused : String) -> String {
  let drat_solver = @sat.CdclSolver::new(record_drat=true)
  drat_solver.ensure_vars(2)
  let _ = drat_solver.add_clause_dimacs([1, 2])
  let _ = drat_solver.add_clause_dimacs([-1, 2])
  let _ = drat_solver.add_clause_dimacs([1, -2])
  let _ = drat_solver.add_clause_dimacs([-1, -2])
  let drat_solved = drat_solver.solve()
  let trace = drat_solver.drat_clauses()
  let drat_ok = drat_solved is @sat.Unsat &&
    @proof.verify_drat_empty_clause(trace)
  let drat_tamper = !@proof.verify_drat_empty_clause([])

  let one = @moonnum.Fraction::of_int(1N)
  let neg_one = @moonnum.Fraction::of_int(-1N)
  let two = @moonnum.Fraction::of_int(2N)
  let neg_two = @moonnum.Fraction::of_int(-2N)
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
  let farkas_ok = @lra.verify_farkas([c1, c2], [one, one])
  let farkas_tamper = !@lra.verify_farkas([c1, c2], [one, two])

  let pool = @ir.TermPool::new()
  let a = pool.var_("a", @ir.Sort::Bool)
  let b = pool.var_("b", @ir.Sort::Bool)
  let formula = pool.app(@ir.Op::And, [a, b], @ir.Sort::Bool)
  let model = @ir.Model::new()
  model.values["a"] = @ir.Value::VBool(true)
  model.values["b"] = @ir.Value::VBool(true)
  let model_ok = @proof.validate_model(pool, [formula], model)
  model.values["b"] = @ir.Value::VBool(false)
  let model_tamper = !@proof.validate_model(pool, [formula], model)

  Json::object({
    "drat": Json::object({
      "accepted": Json::boolean(drat_ok),
      "tamperedRejected": Json::boolean(drat_tamper),
      "traceSteps": Json::number(trace.length().to_double()),
    }),
    "farkas": Json::object({
      "accepted": Json::boolean(farkas_ok),
      "tamperedRejected": Json::boolean(farkas_tamper),
    }),
    "model": Json::object({
      "accepted": Json::boolean(model_ok),
      "tamperedRejected": Json::boolean(model_tamper),
    }),
  }).stringify()
}
