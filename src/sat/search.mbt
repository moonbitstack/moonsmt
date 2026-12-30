///|
fn CdclSolver::propagate(
  self : CdclSolver,
  propagator? : &@ir.TheoryPropagator,
) -> Int32 {
  while self.qhead < self.trail.length() {
    let p = self.trail[self.qhead]
    self.qhead = self.qhead + 1
    if propagator is Some(prop) {
      let res = self.apply_propagator_assign(p, prop)
      if res != -1 {
        return res
      }
    }
    let ws = self.watches[p]
    let mut i = 0
    while i < ws.length() {
      let cid = ws[i]
      let c = self.clauses[cid]
      let false_lit = lit_neg(p)
      if c.lits[0] == false_lit {
        c.lits[0] = c.lits[1]
        c.lits[1] = false_lit
      }
      if self.val(c.lits[0]) == 1 {
        i = i + 1
        continue
      }
      let mut found = false
      for k = 2; k < c.lits.length(); k = k + 1 {
        if self.val(c.lits[k]) != -1 {
          c.lits[1] = c.lits[k]
          c.lits[k] = false_lit
          self.watches[lit_neg(c.lits[1])].push(cid)
          let last = ws.pop().unwrap()
          if i < ws.length() {
            ws[i] = last
          }
          found = true
          break
        }
      }
      if found {
        continue
      }
      if self.val(c.lits[0]) == -1 {
        return cid
      }
      let _ = self.enqueue(c.lits[0], cid)
      i = i + 1
    }
  }
  -1
}

///|
fn CdclSolver::analyze(
  self : CdclSolver,
  conflict_cid : Int32,
) -> (Array[Lit], Int32, Array[Int32]) {
  let out_learnt : Array[Lit] = [0]
  let hints : Array[Int32] = []
  let seen : Array[Bool] = Array::make(self.num_vars + 1, false)
  let mut path_c = 0
  let mut p = -1
  let mut index = self.trail.length() - 1
  let mut cid = conflict_cid
  let cur_lvl = self.decision_level()
  for ;; {
    let c = self.clauses[cid]
    if self.record_drat {
      hints.push(c.proof_id)
    }
    let start = if p == -1 { 0 } else { 1 }
    for j = start; j < c.lits.length(); j = j + 1 {
      let q = c.lits[j]
      let qv = lit_var(q)
      if !seen[qv] && self.level[qv] > 0 {
        self.bump_var(qv)
        seen[qv] = true
        if self.level[qv] >= cur_lvl {
          path_c = path_c + 1
        } else {
          out_learnt.push(q)
        }
      }
    }
    while index >= 0 && !seen[lit_var(self.trail[index])] {
      index = index - 1
    }
    p = self.trail[index]
    index = index - 1
    cid = self.reason[lit_var(p)]
    seen[lit_var(p)] = false
    path_c = path_c - 1
    if path_c <= 0 || cid < 0 {
      break
    }
  }
  out_learnt[0] = lit_neg(p)
  let mut bt_lvl = 0
  if out_learnt.length() > 1 {
    let mut max_i = 1
    for i = 1; i < out_learnt.length(); i = i + 1 {
      let l = self.level[lit_var(out_learnt[i])]
      if l > bt_lvl {
        bt_lvl = l
        max_i = i
      }
    }
    let tmp = out_learnt[1]
    out_learnt[1] = out_learnt[max_i]
    out_learnt[max_i] = tmp
  }
  (out_learnt, bt_lvl, hints)
}

///|
fn CdclSolver::pick_branch_var(self : CdclSolver) -> Int32 {
  if self.random_branch_prob > 0.0 &&
    @moonrand.random(self.rng) < self.random_branch_prob {
    let unassigned : Array[Int32] = []
    for v = 1; v <= self.num_vars; v = v + 1 {
      if self.assigns[v] == 0 {
        unassigned.push(v)
      }
    }
    if unassigned.length() > 0 {
      let idx = @moonrand.randint(
        self.rng,
        0L,
        (unassigned.length() - 1).to_int64(),
      ).to_int()
      return unassigned[idx]
    }
  }
  let mut best_v = 0
  let mut best_act = -1.0
  for v = 1; v <= self.num_vars; v = v + 1 {
    if self.assigns[v] == 0 && self.activity[v] > best_act {
      best_act = self.activity[v]
      best_v = v
    }
  }
  best_v
}
