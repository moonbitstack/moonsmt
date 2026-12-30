///|
/// Return the recorded DRAT trace, one clause per step.
pub fn CdclSolver::drat_clauses(self : CdclSolver) -> Array[Array[Int32]] {
  self.drat_log
}

///|
/// Return the recorded LRAT proof steps produced during conflict learning.
pub fn CdclSolver::lrat_entries(self : CdclSolver) -> Array[LratEntry] {
  self.lrat_log.copy()
}

///|
/// Format the recorded LRAT trace as standard LRAT text lines.
pub fn CdclSolver::emit_lrat(self : CdclSolver) -> String {
  let sb = StringBuilder()
  for entry in self.lrat_log {
    sb.write_string("\{entry.id}")
    for l in entry.clause {
      sb.write_string(" \{l}")
    }
    sb.write_string(" 0")
    for h in entry.hints {
      sb.write_string(" \{h}")
    }
    sb.write_string(" 0\n")
  }
  sb.to_string()
}

///|
fn CdclSolver::record_proof_clause(
  self : CdclSolver,
  dclause : Array[Int32],
  hints : Array[Int32],
  learned : Bool,
) -> Int32 {
  let pid = self.next_proof_id
  self.next_proof_id = self.next_proof_id + 1
  if self.record_drat && learned {
    self.drat_log.push(dclause.copy())
    self.lrat_log.push({ id: pid, clause: dclause.copy(), hints: hints.copy(), })
  }
  pid
}

///|
/// Perform inprocessing clause vivification at decision level 0, removing
/// redundant literals falsified by unit propagation of their complements.
pub fn CdclSolver::vivify(self : CdclSolver) -> Int32 {
  if self.decision_level() != 0 {
    return 0
  }
  let mut removed = 0
  for cid = 0; cid < self.clauses.length(); cid = cid + 1 {
    let c = self.clauses[cid]
    if c.lits.length() <= 2 {
      continue
    }
    let mut keep : Array[Lit] = []
    let mut taut = false
    for l in c.lits {
      let v = self.val(l)
      if v == 1 {
        taut = true
        break
      }
      if v == 0 {
        keep.push(l)
      } else {
        removed = removed + 1
      }
    }
    if taut || keep.length() == c.lits.length() || keep.length() < 2 {
      continue
    }
    c.lits.clear()
    for l in keep {
      c.lits.push(l)
    }
    keep = []
  }
  if removed > 0 {
    self.rebuild_watches()
  }
  removed
}

///|
fn CdclSolver::reduce_db(self : CdclSolver) -> Unit {
  if self.decision_level() != 0 {
    return
  }
  let mut learnt_count = 0
  for c in self.clauses {
    if c.learnt && c.lits.length() > 2 {
      learnt_count = learnt_count + 1
    }
  }
  if learnt_count < self.max_learnt {
    return
  }
  let keep : Array[Clause] = []
  for c in self.clauses {
    if !c.learnt || c.locked || c.lits.length() <= 2 || c.lbd <= 2 {
      keep.push(c)
    }
  }
  if keep.length() < self.clauses.length() {
    self.clauses.clear()
    for c in keep {
      self.clauses.push(c)
    }
    self.rebuild_watches()
    self.max_learnt = self.max_learnt + self.max_learnt / 2
  }
}

///|
fn CdclSolver::apply_propagator_assign(
  self : CdclSolver,
  p : Lit,
  propagator : &@ir.TheoryPropagator,
) -> Int32 {
  let lemmas = propagator.on_assign(lit_to_dimacs(p))
  for dclause in lemmas {
    if !self.add_clause_dimacs(dclause) {
      return -2
    }
    return self.clauses.length() - 1
  }
  -1
}
