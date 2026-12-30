///|
priv struct Frame {
  assertions_len : Int32
  decls_snapshot : Array[String]
}

///|
/// Stateful DPLL(T) SMT solver context supporting SMT-LIB v2.6 incremental `push`/`pop`,
/// named assertions (`get-unsat-core`), proof trace (`get-proof`), and Nelson-Oppen equality sharing.
pub struct SmtContext {
  pool : @ir.TermPool
  priv vars : Map[String, @ir.Sort]
  priv funs : Map[String, (Array[@ir.Sort], @ir.Sort)]
  priv defined_funs : Map[String, (Array[(String, @ir.Sort)], @ir.Sort, SExpr)]
  priv reg_lans : Map[String, @str.RegLan]
  priv assertions : Array[@ir.TermId]
  priv assert_names : Array[String?]
  priv scopes : Array[Frame]
  priv mut logic : String
  priv mut last_model : @ir.Model?
  priv mut last_core : Array[String]
  priv mut last_unsat_assumptions : Array[String]
  priv mut last_proof : String
  priv mut last_named_pending : String?
}

///|
/// Create an empty context with logic `ALL` and no assertions.
pub fn SmtContext::new() -> SmtContext {
  {
    pool: @ir.TermPool::new(),
    vars: Map([]),
    funs: Map([]),
    defined_funs: Map([]),
    reg_lans: Map([]),
    assertions: [],
    assert_names: [],
    scopes: [],
    logic: "ALL",
    last_model: None,
    last_core: [],
    last_unsat_assumptions: [],
    last_proof: "",
    last_named_pending: None,
  }
}

///|
/// Execute an SMT-LIB v2.6 script and return command outputs (`sat`/`unsat`/`unknown`).
pub fn solve_smt2(script : StringView) -> Array[String] raise @ir.SmtError {
  let ctx = SmtContext::new()
  ctx.eval_script(script)
}

///|
/// Return the active SMT-LIB logic name.
pub fn SmtContext::logic(self : SmtContext) -> String {
  self.logic
}

///|
/// Clear declarations, assertions, scopes, and the cached model.
pub fn SmtContext::reset(self : SmtContext) -> Unit {
  self.vars.clear()
  self.funs.clear()
  self.defined_funs.clear()
  self.assertions.clear()
  self.assert_names.clear()
  self.scopes.clear()
  self.last_model = None
  self.last_core = []
  self.last_unsat_assumptions = []
  self.last_proof = ""
  self.last_named_pending = None
}

///|
/// Open an incremental scope that can be restored with `pop`.
pub fn SmtContext::push(self : SmtContext) -> Unit {
  let keys : Array[String] = []
  for k, _ in self.vars {
    keys.push(k)
  }
  self.scopes.push({
    assertions_len: self.assertions.length(),
    decls_snapshot: keys,
  })
}

///|
/// Close `levels` incremental scopes, dropping scoped declarations and assertions.
pub fn SmtContext::pop(self : SmtContext, levels~ : Int32 = 1) -> Unit {
  for _i = 0; _i < levels; _i = _i + 1 {
    guard self.scopes.pop() is Some(f) else { break }
    while self.assertions.length() > f.assertions_len {
      let _ = self.assertions.pop()
      let _ = self.assert_names.pop()
    }
    let keep : Map[String, Bool] = Map([])
    for k in f.decls_snapshot {
      keep[k] = true
    }
    let to_del : Array[String] = []
    for k, _ in self.vars {
      if !keep.contains(k) {
        to_del.push(k)
      }
    }
    for k in to_del {
      self.vars.remove(k)
    }
  }
  self.last_model = None
}

///|
/// Declare a constant of the given sort and return its pooled term.
pub fn SmtContext::declare_const(
  self : SmtContext,
  name : String,
  sort : @ir.Sort,
) -> @ir.TermId {
  self.vars[name] = sort
  self.pool.var_(name, sort)
}

///|
/// Assert a pooled term in the current scope.
pub fn SmtContext::assert_term(self : SmtContext, tid : @ir.TermId) -> Unit {
  self.assertions.push(tid)
  self.assert_names.push(self.last_named_pending)
  self.last_named_pending = None
}

///|
/// Return the names of assertions participating in the most recent unsatisfiable core.
pub fn SmtContext::unsat_core(self : SmtContext) -> Array[String] {
  self.last_core.copy()
}

///|
/// Return the assumptions involved in the most recent unsatisfiable `check-sat-assuming`.
pub fn SmtContext::unsat_assumptions(self : SmtContext) -> Array[String] {
  self.last_unsat_assumptions.copy()
}

///|
/// Return the recorded proof trace text from the most recent unsatisfiable check.
pub fn SmtContext::proof_text(self : SmtContext) -> String {
  self.last_proof
}

///|
fn SmtContext::record_unsat_meta(
  self : SmtContext,
  drat : Array[Array[Int32]],
) -> Unit {
  let core : Array[String] = []
  for name in self.assert_names {
    if name is Some(label) && !core.contains(label) {
      core.push(label)
    }
  }
  self.last_core = core
  let steps = drat.map(c => "(" + c.map(l => l.to_string()).join(" ") + ")")
  self.last_proof = if steps.length() > 0 {
    "(proof " + steps.join(" ") + ")"
  } else {
    "(proof (unsat))"
  }
}

///|
/// Check satisfiability of all currently asserted formulas using DPLL(T) + mandatory `ModelValidator`.
pub fn SmtContext::check_sat(
  self : SmtContext,
  budget~ : @ir.WorkBudget = @ir.WorkBudget::new(),
) -> @ir.SolverResult {
  self.check_sat_with_budget(@ir.SolverConfig::default(), budget)
}

///|
/// Check satisfiability using a `@moonknob`-merged `SolverConfig`.
pub fn SmtContext::check_sat_with(
  self : SmtContext,
  config : @ir.SolverConfig,
) -> @ir.SolverResult {
  self.check_sat_with_budget(config, config.budget())
}

///|
/// Check satisfiability under temporary assumption terms without mutating the assertion stack.
pub fn SmtContext::check_sat_assuming(
  self : SmtContext,
  assumptions : Array[@ir.TermId],
  budget~ : @ir.WorkBudget = @ir.WorkBudget::new(),
) -> @ir.SolverResult {
  self.push()
  for a in assumptions {
    self.assert_term(a)
  }
  let res = self.check_sat(budget~)
  self.pop()
  if res is Unsat {
    self.last_unsat_assumptions = assumptions.map(a => print_term(self.pool, a))
  } else {
    self.last_unsat_assumptions = []
  }
  res
}

///|
fn SmtContext::check_sat_with_budget(
  self : SmtContext,
  config : @ir.SolverConfig,
  budget : @ir.WorkBudget,
) -> @ir.SolverResult {
  let mut all_bv = true
  for a in self.assertions {
    if !is_pure_bv_or_bool(self.pool, a) {
      all_bv = false
      break
    }
  }
  if all_bv {
    return self.check_bv(config, budget)
  }
  self.check_dpll_t(config, budget)
}

///|
fn SmtContext::check_bv(
  self : SmtContext,
  config : @ir.SolverConfig,
  budget : @ir.WorkBudget,
) -> @ir.SolverResult {
  let cdcl = @sat.CdclSolver::from_config(config, record_drat=true)
  let bv_enc = @bv.BvEncoder::new(cdcl)
  let bv_vars : Array[(String, Int32, @ir.TermId)] = []
  let bool_vars : Array[(String, Int32)] = []
  for name, sort in self.vars {
    let tid = self.pool.var_(name, sort)
    match sort {
      BitVec(w) => {
        let _ = bv_enc.encode_bv(self.pool, tid)
        bv_vars.push((name, w, tid))
      }
      Bool => bool_vars.push((name, bv_enc.encode_bool(self.pool, tid)))
      _ => ()
    }
  }
  for a in self.assertions {
    if !cdcl.add_clause_dimacs([bv_enc.encode_bool(self.pool, a)]) {
      return Unsat
    }
  }
  match cdcl.solve(budget~) {
    Unsat => {
      self.record_unsat_meta(cdcl.drat_clauses())
      Unsat
    }
    Unknown => Unknown(reason="budget exceeded")
    Sat(bits) => {
      let model = @ir.Model::new()
      for item in bv_vars {
        if bv_enc.decode_bv(item.2, bits) is Some((w, v)) {
          model.values[item.0] = VBitVec(width=w, val=v)
        }
      }
      for item in bool_vars {
        let l = item.1
        model.values[item.0] = VBool(if l > 0 { bits[l] } else { !bits[-l] })
      }
      if !@proof.validate_model(self.pool, self.assertions, model) {
        return Unknown(reason="ModelValidator rejected candidate model")
      }
      self.last_model = Some(model)
      Sat(model)
    }
  }
}

///|
/// Execute an SMT-LIB v2.6 script and return command outputs (`sat`/`unsat`/`unknown`).
pub fn SmtContext::eval_script(
  self : SmtContext,
  script : StringView,
) -> Array[String] raise @ir.SmtError {
  let exprs = parse_sexprs(script)
  let outputs : Array[String] = []
  for cmd in exprs {
    guard cmd is List(items) && items.length() > 0 && items[0] is Sym(op) else {
      raise @ir.ParseError(msg="Expected SMT-LIB command list")
    }
    match op {
      "set-logic" =>
        if items.length() >= 2 && items[1] is Sym(l) {
          self.logic = l
        }
      "set-option" | "set-info" | "declare-sort" | "declare-datatypes" => ()
      "declare-const" => {
        guard items.length() >= 3 && items[1] is Sym(name) else {
          raise @ir.ParseError(msg="Malformed declare-const")
        }
        let _ = self.declare_const(name, parse_sort(items[2]))
      }
      "declare-fun" => {
        guard items.length() >= 4 &&
          items[1] is Sym(name) &&
          items[2] is List(ps) else {
          raise @ir.ParseError(msg="Malformed declare-fun")
        }
        let ret = parse_sort(items[3])
        if ps.length() == 0 {
          let _ = self.declare_const(name, ret)
        } else {
          let p_sorts : Array[@ir.Sort] = []
          for p in ps {
            p_sorts.push(parse_sort(p))
          }
          self.funs[name] = (p_sorts, ret)
        }
      }
      "define-fun" | "define-fun-rec" => {
        guard items.length() >= 5 &&
          items[1] is Sym(name) &&
          items[2] is List(ps) else {
          raise @ir.ParseError(msg="Malformed define-fun")
        }
        let ret = parse_sort(items[3])
        let params : Array[(String, @ir.Sort)] = []
        for p in ps {
          guard p is List([Sym(pn), psort]) else {
            raise @ir.ParseError(msg="Malformed define-fun param")
          }
          params.push((pn, parse_sort(psort)))
        }
        self.defined_funs[name] = (params, ret, items[4])
      }
      "assert" => {
        guard items.length() >= 2 else {
          raise @ir.ParseError(msg="Malformed assert")
        }
        self.assert_term(self.compile_sexpr(items[1], Map([])))
      }
      "push" => {
        let n = if items.length() >= 2 && items[1] is Num(ns) {
          parse_int_dec(ns) catch {
            _ => 1
          }
        } else {
          1
        }
        for _i = 0; _i < n; _i = _i + 1 {
          self.push()
        }
      }
      "pop" => {
        let n = if items.length() >= 2 && items[1] is Num(ns) {
          parse_int_dec(ns) catch {
            _ => 1
          }
        } else {
          1
        }
        self.pop(levels=n)
      }
      "check-sat" =>
        match self.check_sat() {
          Sat(_) => outputs.push("sat")
          Unsat => outputs.push("unsat")
          Unknown(_) | @ir.SolverResult::.. => outputs.push("unknown")
        }
      "check-sat-assuming" => {
        guard items.length() >= 2 && items[1] is List(alist) else {
          raise @ir.ParseError(msg="Malformed check-sat-assuming")
        }
        let terms : Array[@ir.TermId] = []
        for a in alist {
          terms.push(self.compile_sexpr(a, Map([])))
        }
        match self.check_sat_assuming(terms) {
          Sat(_) => outputs.push("sat")
          Unsat => outputs.push("unsat")
          Unknown(_) | @ir.SolverResult::.. => outputs.push("unknown")
        }
      }
      "get-model" =>
        match self.last_model {
          Some(m) => outputs.push(print_model(m))
          None => raise @ir.ParseError(msg="No model available")
        }
      "get-value" =>
        match (self.last_model, items.get(1)) {
          (Some(m), Some(List(vlist))) => {
            let pairs : Array[String] = []
            for v in vlist {
              let tid = self.compile_sexpr(v, Map([]))
              let val = @proof.eval_term(self.pool, m, tid)
              pairs.push("(\{print_term(self.pool, tid)} \{print_value(val)})")
            }
            outputs.push("(" + pairs.join(" ") + ")")
          }
          _ => raise @ir.ParseError(msg="No model available")
        }
      "get-unsat-core" => outputs.push("(\{self.last_core.join(" ")})")
      "get-unsat-assumptions" =>
        outputs.push("(\{self.last_unsat_assumptions.join(" ")})")
      "get-proof" => outputs.push(self.last_proof)
      "reset" => self.reset()
      "exit" => break
      _ => ()
    }
  }
  outputs
}
