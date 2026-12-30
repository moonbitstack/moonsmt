///|
fn SmtContext::check_dpll_t(
  self : SmtContext,
  config : @ir.SolverConfig,
  budget : @ir.WorkBudget,
) -> @ir.SolverResult {
  let cdcl = @sat.CdclSolver::from_config(config, record_drat=true)
  let atom_of_lit : Map[Int32, (@ir.TermId, Bool)] = Map([])
  let lit_of_term : Map[@ir.TermId, Int32] = Map([])
  let tseitin_true = cdcl.new_var()
  let _ = cdcl.add_clause_dimacs([tseitin_true])

  fn encode_bool_skel(tid : @ir.TermId) -> Int32 {
    if lit_of_term.get(tid) is Some(l) {
      return l
    }
    let lit = match self.pool.node(tid) {
      BoolLit(b) => if b { tseitin_true } else { -tseitin_true }
      App(op=Not, args~, ..) => -encode_bool_skel(args[0])
      App(op=And, args~, ..) => {
        let z = cdcl.new_var()
        let big : Array[Int32] = [z]
        for a in args {
          let la = encode_bool_skel(a)
          let _ = cdcl.add_clause_dimacs([-z, la])
          big.push(-la)
        }
        let _ = cdcl.add_clause_dimacs(big)
        z
      }
      App(op=Or, args~, ..) => {
        let z = cdcl.new_var()
        let big : Array[Int32] = [-z]
        for a in args {
          let la = encode_bool_skel(a)
          let _ = cdcl.add_clause_dimacs([z, -la])
          big.push(la)
        }
        let _ = cdcl.add_clause_dimacs(big)
        z
      }
      App(op=Implies, args~, ..) => {
        let z = cdcl.new_var()
        let a = encode_bool_skel(args[0])
        let b = encode_bool_skel(args[1])
        let _ = cdcl.add_clause_dimacs([-z, -a, b])
        let _ = cdcl.add_clause_dimacs([z, a])
        let _ = cdcl.add_clause_dimacs([z, -b])
        z
      }
      Ite(cond~, then_br~, else_br~, sort=Bool) => {
        let z = cdcl.new_var()
        let c = encode_bool_skel(cond)
        let t = encode_bool_skel(then_br)
        let e = encode_bool_skel(else_br)
        let _ = cdcl.add_clause_dimacs([-z, -c, t])
        let _ = cdcl.add_clause_dimacs([-z, c, e])
        let _ = cdcl.add_clause_dimacs([z, -c, -t])
        let _ = cdcl.add_clause_dimacs([z, c, -e])
        z
      }
      _ => {
        let v = cdcl.new_var()
        atom_of_lit[v] = (tid, true)
        atom_of_lit[-v] = (tid, false)
        v
      }
    }
    lit_of_term[tid] = lit
    lit
  }

  for a in self.assertions {
    if !cdcl.add_clause_dimacs([encode_bool_skel(a)]) {
      return Unsat
    }
  }
  for ;; {
    if !budget.consume() {
      return Unknown(reason="budget exceeded")
    }
    match cdcl.solve(budget~) {
      Unsat => {
        self.record_unsat_meta(cdcl.drat_clauses())
        return Unsat
      }
      Unknown => return Unknown(reason="budget exceeded")
      Sat(bits) => {
        let euf = @euf.EufSolver::new()
        for a in self.assertions {
          euf.register_term(self.pool, a)
        }
        let lra = @lra.LraSolver::new()
        let lia = @lia.LiaSolver::new()
        let str_solver = @str.StrSolver::new()
        let mut has_int = false
        let mut has_real = false
        let mut has_str = false
        for name, sort in self.vars {
          match sort {
            Int => has_int = true
            Real => has_real = true
            Str => {
              has_str = true
              str_solver.add_var(name)
            }
            _ => ()
          }
        }
        let active_lits : Array[Int32] = []
        let model = @ir.Model::new()
        for name, sort in self.vars {
          if sort is Bool {
            let tid = self.pool.var_(name, Bool)
            model.values[name] = match lit_of_term.get(tid) {
              Some(l) => VBool(if l > 0 { bits[l] } else { !bits[-l] })
              None => VBool(false)
            }
          }
        }
        let mut atom_conflict = false
        for v = 1; v < bits.length(); v = v + 1 {
          let key = if bits[v] { v } else { -v }
          if atom_of_lit.get(key) is Some((tid, truth)) {
            active_lits.push(key)
            self.dispatch_theory_atom(
              tid, truth, euf, lra, lia, str_solver, has_int,
            )
          }
        }
        if !euf.check() {
          atom_conflict = true
        }
        if !atom_conflict && has_real {
          match lra.check() {
            Some(sol) =>
              for k, fv in sol {
                model.values[k] = VReal(fv)
              }
            None => atom_conflict = true
          }
        }
        if !atom_conflict && has_int {
          match lia.check() {
            Some(sol) =>
              for k, iv in sol {
                model.values[k] = VInt(iv)
              }
            None => atom_conflict = true
          }
        }
        if !atom_conflict && has_str {
          match str_solver.check() {
            Some(sol) =>
              for k, sv in sol {
                if !k.has_prefix("__lit:") {
                  model.values[k] = VString(sv)
                }
              }
            None => atom_conflict = true
          }
        }
        if atom_conflict {
          let block = active_lits.map(l => -l)
          if block.length() == 0 || !cdcl.add_clause_dimacs(block) {
            self.record_unsat_meta(cdcl.drat_clauses())
            return Unsat
          }
          continue
        }
        for name, sort in self.vars {
          if sort is Uninterpreted(sname) {
            model.values[name] = VUninterpreted(
              sname,
              euf.rep(self.pool.var_(name, sort)),
            )
          }
        }
        if has_int || has_real {
          let arith_vars : Array[(String, @ir.TermId)] = []
          for name, sort in self.vars {
            if sort is (Int | Real) {
              arith_vars.push((name, self.pool.var_(name, sort)))
            }
          }
          let mut shared_changed = true
          while shared_changed {
            shared_changed = false
            for i = 0; i < arith_vars.length(); i = i + 1 {
              for j = i + 1; j < arith_vars.length(); j = j + 1 {
                let (n1, t1) = arith_vars[i]
                let (n2, t2) = arith_vars[j]
                if model.get(n1) == model.get(n2) && euf.rep(t1) != euf.rep(t2) {
                  euf.assert_eq(t1, t2)
                  shared_changed = true
                }
              }
            }
            if shared_changed && !euf.check() {
              atom_conflict = true
              break
            }
          }
          if atom_conflict {
            let block = active_lits.map(l => -l)
            if block.length() == 0 || !cdcl.add_clause_dimacs(block) {
              self.record_unsat_meta(cdcl.drat_clauses())
              return Unsat
            }
            continue
          }
        }
        if !@proof.validate_model(self.pool, self.assertions, model) {
          let block = active_lits.map(l => -l)
          if block.length() == 0 || !cdcl.add_clause_dimacs(block) {
            self.record_unsat_meta(cdcl.drat_clauses())
            return Unsat
          }
          continue
        }
        self.last_model = Some(model)
        return Sat(model)
      }
    }
  }
}

///|
fn SmtContext::dispatch_theory_atom(
  self : SmtContext,
  tid : @ir.TermId,
  truth : Bool,
  euf : @euf.EufSolver,
  lra : @lra.LraSolver,
  lia : @lia.LiaSolver,
  str_solver : @str.StrSolver,
  has_int : Bool,
) -> Unit {
  match self.pool.node(tid) {
    Distinct(args~) =>
      if truth {
        for i = 0; i < args.length(); i = i + 1 {
          for j = i + 1; j < args.length(); j = j + 1 {
            euf.assert_neq(args[i], args[j])
          }
        }
      }
    App(op=Eq, args~, ..) =>
      if self.pool.sort_of(args[0]) is (Int | Real) {
        let coeffs : Map[String, @moonnum.Fraction] = Map([])
        if extract_linear_expr(
            self.pool,
            args[0],
            @moonnum.Fraction::of_int(@bigint.BigInt::from_int(1)),
            coeffs,
          )
          is Some(c0) &&
          extract_linear_expr(
            self.pool,
            args[1],
            @moonnum.Fraction::of_int(@bigint.BigInt::from_int(-1)),
            coeffs,
          )
          is Some(c1) {
          let rhs = -c0.add(c1)
          let terms : Array[(String, @moonnum.Fraction)] = []
          for k, val in coeffs {
            terms.push((k, val))
          }
          if truth {
            lra.add_eq(terms, rhs)
            if has_int {
              lia.add_eq(
                terms.map(p => (p.0, p.1.numerator())),
                rhs.numerator(),
              )
            }
          }
        }
      } else if self.pool.sort_of(args[0]) is Str {
        match (self.pool.node(args[0]), self.pool.node(args[1])) {
          (Var(name=v, ..), StrLit(lit)) | (StrLit(lit), Var(name=v, ..)) =>
            if truth {
              str_solver.assert_eq_lit(v, lit)
            } else {
              let k = "__lit:\{lit}"
              str_solver.assert_eq_lit(k, lit)
              str_solver.assert_neq(v, k)
            }
          (Var(name=v1, ..), Var(name=v2, ..)) =>
            if truth {
              str_solver.assert_eq_var(v1, v2)
            } else {
              str_solver.assert_neq(v1, v2)
            }
          (Var(name=target, ..), App(op=StrConcat, args=cargs, ..))
          | (App(op=StrConcat, args=cargs, ..), Var(name=target, ..)) if truth => {
            let parts : Array[String] = []
            for ca in cargs {
              match self.pool.node(ca) {
                Var(name=pn, ..) => parts.push(pn)
                StrLit(lit) => {
                  let k = "__lit:\{lit}"
                  str_solver.assert_eq_lit(k, lit)
                  parts.push(k)
                }
                _ => ()
              }
            }
            str_solver.assert_concat(target, parts)
          }
          _ => ()
        }
      } else if truth {
        euf.assert_eq(args[0], args[1])
      } else {
        euf.assert_neq(args[0], args[1])
      }
    App(op=StrInRe(pat), args~, ..) =>
      if self.pool.node(args[0]) is Var(name=v, ..) &&
        self.reg_lans.get(pat) is Some(re) {
        str_solver.assert_in_re(v, re, polarity=truth)
      }
    App(op=StrPrefixOf, args~, ..) =>
      if self.pool.node(args[0]) is StrLit(p) &&
        self.pool.node(args[1]) is Var(name=v, ..) {
        str_solver.assert_prefixof(p, v, polarity=truth)
      }
    App(op=StrSuffixOf, args~, ..) =>
      if self.pool.node(args[0]) is StrLit(suf) &&
        self.pool.node(args[1]) is Var(name=v, ..) {
        str_solver.assert_suffixof(suf, v, polarity=truth)
      }
    App(op=StrContains, args~, ..) =>
      if self.pool.node(args[0]) is Var(name=v, ..) &&
        self.pool.node(args[1]) is StrLit(sub) {
        str_solver.assert_contains(v, sub, polarity=truth)
      }
    App(op=Lt | Le | Gt | Ge as op, args~, ..) => {
      let coeffs : Map[String, @moonnum.Fraction] = Map([])
      if extract_linear_expr(
          self.pool,
          args[0],
          @moonnum.Fraction::of_int(@bigint.BigInt::from_int(1)),
          coeffs,
        )
        is Some(c0) &&
        extract_linear_expr(
          self.pool,
          args[1],
          @moonnum.Fraction::of_int(@bigint.BigInt::from_int(-1)),
          coeffs,
        )
        is Some(c1) {
        let rhs = -c0.add(c1)
        let terms : Array[(String, @moonnum.Fraction)] = []
        for k, val in coeffs {
          terms.push((k, val))
        }
        let eff_op = if truth {
          op
        } else {
          match op {
            Lt => Ge
            Le => Gt
            Gt => Le
            _ => Lt
          }
        }
        let (le_terms, le_rhs, strict) = match eff_op {
          Le => (terms, rhs, false)
          Lt => (terms, rhs, true)
          Ge => (terms.map(p => (p.0, -p.1)), -rhs, false)
          _ => (terms.map(p => (p.0, -p.1)), -rhs, true)
        }
        lra.add_le(le_terms, le_rhs, strict~)
        if has_int {
          let iterms = le_terms.map(p => (p.0, p.1.numerator()))
          let irhs = le_rhs.numerator()
          if strict {
            lia.add_lt(iterms, irhs)
          } else {
            lia.add_le(iterms, irhs)
          }
        }
      }
    }
    _ => ()
  }
}
