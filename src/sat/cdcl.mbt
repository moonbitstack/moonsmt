///|
/// Modern CDCL SAT solver with two-watched literals, 1-UIP conflict learning,
/// LBD clause management, Luby restarts, vivification, incremental push/pop,
/// DRAT/LRAT trace emission, and IPASIR-UP propagator hook.
struct CdclSolver {
  mut num_vars : Int32
  clauses : Array[Clause]
  watches : Array[Array[Int32]] // indexed by Lit
  assigns : Array[Int32] // 0 = unassigned, 1 = true, -1 = false
  level : Array[Int32]
  reason : Array[Int32] // clause index or -1
  trail : Array[Lit]
  trail_lim : Array[Int32]
  mut qhead : Int32
  activity : Array[Double]
  mut var_inc : Double
  drat_log : Array[Array[Int32]]
  lrat_log : Array[LratEntry]
  mut next_proof_id : Int32
  record_drat : Bool
  scope_marks : Array[Int32]
  saved_phase : Array[Bool]
  phase_saving : Bool
  rng : @splitmix.SplitMix64
  random_branch_prob : Double
  mut max_learnt : Int32
  mut conflicts : Int32
}

///|
/// Create a solver; optional flags select DRAT/LRAT recording, deterministic seed,
/// random branching probability, and phase saving.
pub fn CdclSolver::new(
  record_drat~ : Bool = false,
  seed~ : UInt64 = 0UL,
  random_branch_prob~ : Double = 0.0,
  phase_saving~ : Bool = true,
) -> CdclSolver {
  {
    num_vars: 0,
    clauses: [],
    watches: [[], []],
    assigns: [0],
    level: [0],
    reason: [-1],
    trail: [],
    trail_lim: [],
    qhead: 0,
    activity: [0.0],
    var_inc: 1.0,
    drat_log: [],
    lrat_log: [],
    next_proof_id: 1,
    record_drat,
    scope_marks: [],
    saved_phase: [true],
    phase_saving,
    rng: @splitmix.SplitMix64::from_state(seed),
    random_branch_prob,
    max_learnt: 1024,
    conflicts: 0,
  }
}

///|
/// Create a solver from a `SolverConfig`, optionally recording DRAT/LRAT clauses.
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
  self.watches.push([])
  self.watches.push([])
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
/// Leave the most recent incremental scope and drop its clauses.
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
  if from_clause >= 0 && from_clause < self.clauses.length() {
    self.clauses[from_clause].locked = true
  }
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
    let r = self.reason[v]
    if r >= 0 && r < self.clauses.length() {
      self.clauses[r].locked = false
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
      return true
    }
    if !seen.contains(l) {
      seen[l] = true
      lits.push(l)
    }
  }
  self.add_clause_lits(lits, learned=false, hints=[])
}

///|
fn CdclSolver::add_clause_lits(
  self : CdclSolver,
  lits : Array[Lit],
  learned~ : Bool,
  hints~ : Array[Int32],
) -> Bool {
  if lits.length() == 0 {
    let _ = self.record_proof_clause([], hints, true)
    return false
  }
  if lits.length() == 1 {
    let _ = self.record_proof_clause([lit_to_dimacs(lits[0])], hints, learned)
    if !self.enqueue(lits[0], -1) {
      let _ = self.record_proof_clause([], hints, true)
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
      let _ = self.record_proof_clause([], hints, true)
      return false
    }
    if unassigned.length() == 1 {
      let u = unassigned[0]
      let _ = self.record_proof_clause([lit_to_dimacs(u)], hints, learned)
      if !self.enqueue(u, -1) {
        let _ = self.record_proof_clause([], hints, true)
        return false
      }
      return true
    }
  }
  let lbd = if learned { compute_lbd(lits, self.level) } else { 0 }
  let pid = self.record_proof_clause(lits.map(lit_to_dimacs), hints, learned)
  let cid = self.clauses.length()
  self.clauses.push({
    lits,
    learnt: learned,
    lbd,
    locked: false,
    proof_id: pid,
  })
  self.watches[lit_neg(lits[0])].push(cid)
  self.watches[lit_neg(lits[1])].push(cid)
  if self.decision_level() == 0 {
    self.qhead = 0
  }
  true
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
  for cid = 0; cid < self.clauses.length(); cid = cid + 1 {
    let c = self.clauses[cid]
    if c.lits.length() == 1 {
      if !self.enqueue(c.lits[0], -1) {
        let _ = self.record_proof_clause([], [], true)
        return Unsat
      }
    }
  }
  let _ = self.vivify()
  let mut assumption_idx = 0
  let mut restart_idx = 1
  let mut restart_conflicts = 0
  let mut restart_limit = luby(restart_idx) * 100
  for ;; {
    if !budget.consume() {
      return Unknown
    }
    let confl = self.propagate(propagator?)
    if confl == -2 {
      let _ = self.record_proof_clause([], [], true)
      return Unsat
    }
    if confl >= 0 {
      self.conflicts = self.conflicts + 1
      restart_conflicts = restart_conflicts + 1
      if self.decision_level() == 0 {
        let _ = self.record_proof_clause([], [], true)
        return Unsat
      }
      let (learnt, bt_lvl, hints) = self.analyze(confl)
      self.cancel_until(bt_lvl)
      if propagator is Some(prop) {
        prop.pop(bt_lvl)
      }
      let _ = self.add_clause_lits(learnt, learned=true, hints~)
      if learnt.length() > 1 {
        let _ = self.enqueue(learnt[0], self.clauses.length() - 1)
      }
      self.var_inc = self.var_inc / 0.95
      if assumptions.length() == 0 && restart_conflicts >= restart_limit {
        self.cancel_until(0)
        if propagator is Some(prop) {
          prop.pop(0)
        }
        self.reduce_db()
        restart_conflicts = 0
        restart_idx = restart_idx + 1
        restart_limit = luby(restart_idx) * 100
      }
      continue
    }
    if propagator is Some(prop) {
      if prop.check_final() is Some(lemmas) {
        let mut added = false
        for dclause in lemmas {
          added = true
          if !self.add_clause_dimacs(dclause) {
            let _ = self.record_proof_clause([], [], true)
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
