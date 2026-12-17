///|
/// Literal encoding: positive literal `2 * var`, negative literal `2 * var + 1` (var >= 1).
pub type Lit = Int32

///|
/// Encode variable `v` as a positive internal literal.
pub fn pos_lit(v : Int32) -> Lit {
  v * 2
}

///|
/// Encode variable `v` as a negative internal literal.
pub fn neg_lit(v : Int32) -> Lit {
  v * 2 + 1
}

///|
/// Return the variable index encoded by `l`.
pub fn lit_var(l : Lit) -> Int32 {
  l / 2
}

///|
/// Return `true` when `l` is a negative literal.
pub fn lit_sign(l : Lit) -> Bool {
  l % 2 == 1
}

///|
/// Return the complement of literal `l`.
pub fn lit_neg(l : Lit) -> Lit {
  l ^ 1
}

///|
/// Convert signed DIMACS-style literal (`+v` / `-v`, `v >= 1`) to internal `Lit`.
pub fn lit_from_dimacs(d : Int32) -> Lit {
  if d > 0 {
    pos_lit(d)
  } else {
    neg_lit(-d)
  }
}

///|
/// Convert an internal literal back to signed DIMACS form.
pub fn lit_to_dimacs(l : Lit) -> Int32 {
  let v = lit_var(l)
  if lit_sign(l) {
    -v
  } else {
    v
  }
}

///|
/// Outcome of `CdclSolver::solve`.
#derive(Eq, @debug.Debug)
pub(all) enum SatResult {
  Sat(Array[Bool])
  Unsat
  Unknown
}

///|
priv struct Clause {
  lits : Array[Lit]
}

///|
/// Modern CDCL SAT solver with two-watched literals, 1-UIP conflict learning,
/// incremental assumptions/push-pop, DRAT trace emission, and IPASIR-UP propagator hook.
pub struct CdclSolver {
  priv mut num_vars : Int32
  priv clauses : Array[Clause]
  priv watches : Array[Array[Int32]] // indexed by Lit
  priv assigns : Array[Int32] // 0 = unassigned, 1 = true, -1 = false
  priv level : Array[Int32]
  priv reason : Array[Int32] // clause index or -1
  priv trail : Array[Lit]
  priv trail_lim : Array[Int32]
  priv mut qhead : Int32
  priv activity : Array[Double]
  priv mut var_inc : Double
  priv drat_log : Array[Array[Int32]]
  priv record_drat : Bool
  priv scope_marks : Array[Int32] // clause count per push
  priv saved_phase : Array[Bool]
  priv phase_saving : Bool
  priv rng : @splitmix.SplitMix64
  priv random_branch_prob : Double
}

///|
/// Create a solver; optional flags select DRAT recording, deterministic seed, random branching probability, and phase saving.
pub fn CdclSolver::new(
  record_drat~ : Bool = false,
  seed~ : UInt64 = 0UL,
  random_branch_prob~ : Double = 0.0,
  phase_saving~ : Bool = true,
) -> CdclSolver {
  {
    num_vars: 0,
    clauses: [],
    watches: [[], []], // dummy for var 0
    assigns: [0],
    level: [0],
    reason: [-1],
    trail: [],
    trail_lim: [],
    qhead: 0,
    activity: [0.0],
    var_inc: 1.0,
    drat_log: [],
    record_drat,
    scope_marks: [],
    saved_phase: [true],
    phase_saving,
    rng: @splitmix.SplitMix64::from_state(seed),
    random_branch_prob,
  }
}

///|
/// Create a solver from a `SolverConfig`, optionally recording DRAT clauses.
pub fn CdclSolver::from_config(
  config : @ir.SolverConfig,
  record_drat~ : Bool = false,
) -> CdclSolver {
  CdclSolver::new(
    record_drat~,
    seed=config.seed,
    random_branch_prob=config.random_branch_prob,
    phase_saving=config.phase_saving,
  )
}

///|
/// Allocate a fresh variable and return its DIMACS index.
pub fn CdclSolver::new_var(self : CdclSolver) -> Int32 {
  self.num_vars = self.num_vars + 1
  let v = self.num_vars
  self.watches.push([]) // pos
  self.watches.push([]) // neg
  self.assigns.push(0)
  self.level.push(0)
  self.reason.push(-1)
  self.activity.push(0.0)
  self.saved_phase.push(true)
  v
}

///|
/// Grow the solver until variables `1..=n` exist.
pub fn CdclSolver::ensure_vars(self : CdclSolver, n : Int32) -> Unit {
  while self.num_vars < n {
    let _ = self.new_var()
  }
}

///|
/// Enter an incremental scope.
pub fn CdclSolver::push(self : CdclSolver) -> Unit {
  self.scope_marks.push(self.clauses.length())
}

///|
/// Leave the most recent incremental scope and drop its clauses and variables.
pub fn CdclSolver::pop(self : CdclSolver) -> Unit {
  guard self.scope_marks.pop() is Some(mark) else { return }
  self.cancel_until(0)
  while self.clauses.length() > mark {
    let _ = self.clauses.pop()
  }
  self.rebuild_watches()
}

///|
fn CdclSolver::rebuild_watches(self : CdclSolver) -> Unit {
  for i = 0; i < self.watches.length(); i = i + 1 {
    self.watches[i].clear()
  }
  for cid = 0; cid < self.clauses.length(); cid = cid + 1 {
    let c = self.clauses[cid]
    if c.lits.length() >= 2 {
      self.watches[lit_neg(c.lits[0])].push(cid)
      self.watches[lit_neg(c.lits[1])].push(cid)
    }
  }
}

///|
fn CdclSolver::val(self : CdclSolver, l : Lit) -> Int32 {
  let a = self.assigns[lit_var(l)]
  if a == 0 {
    0
  } else if lit_sign(l) {
    -a
  } else {
    a
  }
}

///|
fn CdclSolver::decision_level(self : CdclSolver) -> Int32 {
  self.trail_lim.length()
}

///|
fn CdclSolver::enqueue(self : CdclSolver, l : Lit, from_clause : Int32) -> Bool {
  let cur = self.val(l)
  if cur != 0 {
    return cur == 1
  }
  let v = lit_var(l)
  self.assigns[v] = if lit_sign(l) { -1 } else { 1 }
  self.level[v] = self.decision_level()
  self.reason[v] = from_clause
  self.trail.push(l)
  true
}

///|
fn CdclSolver::cancel_until(self : CdclSolver, lvl : Int32) -> Unit {
  if self.decision_level() <= lvl {
    return
  }
  let target_lim = self.trail_lim[lvl]
  while self.trail.length() > target_lim {
    let l = self.trail.pop().unwrap()
    let v = lit_var(l)
    if self.phase_saving && self.assigns[v] != 0 {
      self.saved_phase[v] = self.assigns[v] == 1
    }
    self.assigns[v] = 0
    self.reason[v] = -1
  }
  while self.trail_lim.length() > lvl {
    let _ = self.trail_lim.pop()
  }
  self.qhead = self.trail.length()
}

///|
fn CdclSolver::bump_var(self : CdclSolver, v : Int32) -> Unit {
  self.activity[v] = self.activity[v] + self.var_inc
  if self.activity[v] > 1.0e100 {
    for i = 1; i <= self.num_vars; i = i + 1 {
      self.activity[i] = self.activity[i] * 1.0e-100
    }
    self.var_inc = self.var_inc * 1.0e-100
  }
}

///|
/// Add a DIMACS clause (`[+1, -2]` means `x1 \/ ~x2`). Returns false if trivially unsat at level 0.
pub fn CdclSolver::add_clause_dimacs(
  self : CdclSolver,
  dclause : Array[Int32],
) -> Bool {
  let lits : Array[Lit] = []
  let seen : Map[Int32, Bool] = Map([])
  for d in dclause {
    let v = if d > 0 { d } else { -d }
    self.ensure_vars(v)
    let l = lit_from_dimacs(d)
    if seen.contains(lit_neg(l)) {
      return true // tautology
    }
    if !seen.contains(l) {
      seen[l] = true
      lits.push(l)
    }
  }
  self.add_clause_lits(lits, learned=false)
}

///|
fn CdclSolver::add_clause_lits(
  self : CdclSolver,
  lits : Array[Lit],
  learned~ : Bool,
) -> Bool {
  if lits.length() == 0 {
    if self.record_drat {
      self.drat_log.push([])
    }
    return false
  }
  if lits.length() == 1 {
    if self.record_drat && learned {
      self.drat_log.push([lit_to_dimacs(lits[0])])
    }
    if !self.enqueue(lits[0], -1) {
      if self.record_drat {
        self.drat_log.push([])
      }
      return false
    }
    return true
  }
  if self.decision_level() == 0 {
    let unassigned : Array[Lit] = []
    for l in lits {
      let v = self.val(l)
      if v == 1 {
        return true
      }
      if v == 0 {
        unassigned.push(l)
      }
    }
    if unassigned.length() == 0 {
      if self.record_drat {
        self.drat_log.push([])
      }
      return false
    }
    if unassigned.length() == 1 {
      let u = unassigned[0]
      if self.record_drat && learned {
        self.drat_log.push([lit_to_dimacs(u)])
      }
      if !self.enqueue(u, -1) {
        if self.record_drat {
          self.drat_log.push([])
        }
        return false
      }
      return true
    }
  }
  let cid = self.clauses.length()
  self.clauses.push({ lits, })
  self.watches[lit_neg(lits[0])].push(cid)
  self.watches[lit_neg(lits[1])].push(cid)
  if self.record_drat && learned {
    self.drat_log.push(lits.map(lit_to_dimacs))
  }
  if self.decision_level() == 0 {
    self.qhead = 0
  }
  true
}

///|
fn CdclSolver::propagate(self : CdclSolver) -> Int32 {
  while self.qhead < self.trail.length() {
    let p = self.trail[self.qhead]
    self.qhead = self.qhead + 1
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
      // Unit or conflict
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
) -> (Array[Lit], Int32) {
  let out_learnt : Array[Lit] = [0] // placeholder for asserting lit
  let seen : Array[Bool] = Array::make(self.num_vars + 1, false)
  let mut path_c = 0
  let mut p = -1
  let mut index = self.trail.length() - 1
  let mut cid = conflict_cid
  let cur_lvl = self.decision_level()
  for ;; {
    let c = self.clauses[cid]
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
  (out_learnt, bt_lvl)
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

///|
/// Solve with optional assumptions, deterministic step budget, and optional IPASIR-UP propagator.
pub fn CdclSolver::solve(
  self : CdclSolver,
  assumptions~ : Array[Int32] = [],
  budget~ : @ir.WorkBudget = @ir.WorkBudget::new(),
  propagator? : &@ir.TheoryPropagator,
) -> SatResult {
  self.cancel_until(0)
  self.qhead = 0
  // Enqueue level-0 unit clauses.
  for cid = 0; cid < self.clauses.length(); cid = cid + 1 {
    let c = self.clauses[cid]
    if c.lits.length() == 1 {
      if !self.enqueue(c.lits[0], -1) {
        if self.record_drat {
          self.drat_log.push([])
        }
        return Unsat
      }
    }
  }
  let mut assumption_idx = 0
  for ;; {
    if !budget.consume() {
      return Unknown
    }
    let confl = self.propagate()
    if confl >= 0 {
      if self.decision_level() == 0 {
        if self.record_drat {
          self.drat_log.push([])
        }
        return Unsat
      }
      let (learnt, bt_lvl) = self.analyze(confl)
      self.cancel_until(bt_lvl)
      if propagator is Some(prop) {
        prop.pop(bt_lvl)
      }
      let _ = self.add_clause_lits(learnt, learned=true)
      if learnt.length() > 1 {
        let _ = self.enqueue(learnt[0], self.clauses.length() - 1)
      }
      self.var_inc = self.var_inc / 0.95
      continue
    }
    // Theory propagation hook (IPASIR-UP).
    if propagator is Some(prop) {
      if prop.check_final() is Some(lemmas) {
        let mut added = false
        for dclause in lemmas {
          added = true
          if !self.add_clause_dimacs(dclause) {
            if self.record_drat {
              self.drat_log.push([])
            }
            return Unsat
          }
        }
        if added {
          self.cancel_until(0)
          self.qhead = 0
          prop.pop(0)
          continue
        }
      }
    }
    // Assumptions first.
    if assumption_idx < assumptions.length() {
      let d = assumptions[assumption_idx]
      assumption_idx = assumption_idx + 1
      let l = lit_from_dimacs(d)
      if self.val(l) == -1 {
        self.cancel_until(0)
        return Unsat
      }
      if self.val(l) == 0 {
        self.trail_lim.push(self.trail.length())
        if propagator is Some(prop) {
          prop.push()
        }
        let _ = self.enqueue(l, -1)
      }
      continue
    }
    // Decide next variable.
    let v = self.pick_branch_var()
    if v == 0 {
      let model : Array[Bool] = Array::make(self.num_vars + 1, false)
      for i = 1; i <= self.num_vars; i = i + 1 {
        model[i] = self.assigns[i] == 1
      }
      return Sat(model)
    }
    self.trail_lim.push(self.trail.length())
    if propagator is Some(prop) {
      prop.push()
    }
    let polarity = if self.random_branch_prob > 0.0 &&
      @moonrand.random(self.rng) < self.random_branch_prob {
      @moonrand.bernoulli(self.rng)
    } else if self.phase_saving {
      self.saved_phase[v]
    } else {
      true
    }
    let dec_lit = if polarity { pos_lit(v) } else { neg_lit(v) }
    let _ = self.enqueue(dec_lit, -1)
  }
}

///|
/// Return the recorded DRAT trace, one clause per step.
pub fn CdclSolver::drat_clauses(self : CdclSolver) -> Array[Array[Int32]] {
  self.drat_log
}
