///|
/// Stratified RC2 weighted partial MaxSAT solver using Iterative Totalizer
/// cardinality relaxation over `@sat.CdclSolver`.
struct Rc2Solver {
  mut num_vars : Int32
  hard : Array[Array[Int32]]
  soft : Array[SoftClause]
}

///|
/// Create an empty `Rc2Solver`.
pub fn Rc2Solver::new() -> Rc2Solver {
  { num_vars: 0, hard: [], soft: [], }
}

///|
/// Ensure at least `n` Boolean variables exist.
pub fn Rc2Solver::ensure_vars(self : Rc2Solver, n : Int32) -> Unit {
  if n > self.num_vars {
    self.num_vars = n
  }
}

///|
/// Add a hard clause that must be satisfied.
pub fn Rc2Solver::add_hard(self : Rc2Solver, clause : Array[Int32]) -> Unit {
  for l in clause {
    self.ensure_vars(if l > 0 { l } else { -l })
  }
  self.hard.push(clause)
}

///|
/// Add a soft clause with non-negative `weight` incurred when falsified.
pub fn Rc2Solver::add_soft(
  self : Rc2Solver,
  clause : Array[Int32],
  weight~ : Int64 = 1L,
) -> Unit {
  for l in clause {
    self.ensure_vars(if l > 0 { l } else { -l })
  }
  self.soft.push({ lits: clause, weight, })
}

///|
/// Solve the weighted partial MaxSAT instance and return optimal falsified weight and model.
pub fn Rc2Solver::solve(self : Rc2Solver) -> MaxSatResult {
  let base = @sat.CdclSolver::new()
  base.ensure_vars(self.num_vars)
  for h in self.hard {
    if !base.add_clause_dimacs(h) {
      return Unsat
    }
  }
  guard base.solve() is @sat.Sat(init_model) else { return Unsat }
  let mut best_model = init_model
  let mut best_cost = eval_cost(self.soft, best_model)
  if best_cost == 0L {
    return Optimal(cost=0L, model=best_model)
  }
  let mut all_unit = true
  for s in self.soft {
    if s.weight != 1L {
      all_unit = false
      break
    }
  }
  if all_unit {
    let mut lo = 0L
    let mut hi = best_cost
    while lo < hi {
      let mid = (lo + hi - 1L) / 2L
      let solver = @sat.CdclSolver::new()
      solver.ensure_vars(self.num_vars)
      let mut ok = true
      for h in self.hard {
        if !solver.add_clause_dimacs(h) {
          ok = false
          break
        }
      }
      if !ok {
        lo = mid + 1L
        continue
      }
      let rels : Array[Int32] = []
      for s in self.soft {
        let r = solver.new_var()
        rels.push(r)
        let c = s.lits.copy()
        c.push(r)
        if !solver.add_clause_dimacs(c) {
          ok = false
          break
        }
      }
      if !ok {
        lo = mid + 1L
        continue
      }
      if !encode_at_most_k(solver, rels, mid.to_int()) {
        lo = mid + 1L
        continue
      }
      match solver.solve() {
        @sat.Sat(m) => {
          let trimmed : Array[Bool] = []
          for v = 0; v <= self.num_vars; v = v + 1 {
            trimmed.push(if v < m.length() { m[v] } else { false })
          }
          let c = eval_cost(self.soft, trimmed)
          if c < best_cost {
            best_cost = c
            best_model = trimmed
          }
          hi = if c < mid { c } else { mid }
        }
        _ => lo = mid + 1L
      }
    }
    return Optimal(cost=best_cost, model=best_model)
  }
  // Stratified relaxation: collect distinct positive weights descending and
  // minimize the number of falsified soft clauses at each weight stratum.
  let strata : Array[Int64] = []
  for s in self.soft {
    if s.weight > 0L && !strata.contains(s.weight) {
      strata.push(s.weight)
    }
  }
  strata.sort()
  strata.rev_in_place()
  let extra_hard : Array[Array[Int32]] = []
  let locked_rels : Array[Array[Int32]] = []
  let locked_ks : Array[Int32] = []
  let mut next_var = self.num_vars
  for w in strata {
    let cur_rels : Array[Int32] = []
    let cur_clauses : Array[Array[Int32]] = []
    for s in self.soft {
      if s.weight == w {
        next_var = next_var + 1
        let r = next_var
        cur_rels.push(r)
        let c = s.lits.copy()
        c.push(r)
        cur_clauses.push(c)
      }
    }
    let mut lo = 0
    let mut hi = cur_rels.length()
    while lo < hi {
      let mid = (lo + hi) / 2
      let solver = @sat.CdclSolver::new()
      solver.ensure_vars(next_var)
      let mut ok = true
      for h in self.hard {
        if !solver.add_clause_dimacs(h) {
          ok = false
          break
        }
      }
      if ok {
        for h in extra_hard {
          if !solver.add_clause_dimacs(h) {
            ok = false
            break
          }
        }
      }
      if ok {
        for i = 0; i < locked_rels.length(); i = i + 1 {
          if !encode_at_most_k(solver, locked_rels[i], locked_ks[i]) {
            ok = false
            break
          }
        }
      }
      if ok {
        for c in cur_clauses {
          if !solver.add_clause_dimacs(c) {
            ok = false
            break
          }
        }
      }
      if ok && !encode_at_most_k(solver, cur_rels, mid) {
        ok = false
      }
      if !ok {
        lo = mid + 1
        continue
      }
      match solver.solve() {
        @sat.Sat(m) => {
          let trimmed : Array[Bool] = []
          for v = 0; v <= self.num_vars; v = v + 1 {
            trimmed.push(if v < m.length() { m[v] } else { false })
          }
          let cost = eval_cost(self.soft, trimmed)
          if cost < best_cost {
            best_cost = cost
            best_model = trimmed
          }
          hi = mid
        }
        _ => lo = mid + 1
      }
    }
    for c in cur_clauses {
      extra_hard.push(c)
    }
    locked_rels.push(cur_rels)
    locked_ks.push(lo)
  }
  Optimal(cost=best_cost, model=best_model)
}

///|
/// Weighted partial MaxSAT solver façade backed by `Rc2Solver`.
struct MaxSatSolver {
  inner : Rc2Solver
}

///|
/// Create an empty MaxSAT solver.
pub fn MaxSatSolver::new() -> MaxSatSolver {
  { inner: Rc2Solver::new(), }
}

///|
/// Ensure at least `n` Boolean variables exist.
pub fn MaxSatSolver::ensure_vars(self : MaxSatSolver, n : Int32) -> Unit {
  self.inner.ensure_vars(n)
}

///|
/// Add a hard clause that must be satisfied.
pub fn MaxSatSolver::add_hard(
  self : MaxSatSolver,
  clause : Array[Int32],
) -> Unit {
  self.inner.add_hard(clause)
}

///|
/// Add a soft clause with non-negative `weight` incurred when falsified.
pub fn MaxSatSolver::add_soft(
  self : MaxSatSolver,
  clause : Array[Int32],
  weight~ : Int64 = 1L,
) -> Unit {
  self.inner.add_soft(clause, weight~)
}

///|
/// Solve the weighted partial MaxSAT instance and return the optimal cost and model.
pub fn MaxSatSolver::solve(self : MaxSatSolver) -> MaxSatResult {
  self.inner.solve()
}
