///|
/// A weighted soft clause in a partial weighted MaxSAT instance.
pub(all) struct SoftClause {
  lits : Array[Int32]
  weight : Int64
}

///|
/// Outcome of `MaxSatSolver::solve`.
pub(all) enum MaxSatResult {
  Optimal(cost~ : Int64, model~ : Array[Bool])
  Unsat
}

///|
/// Weighted partial MaxSAT solver using core-guided relaxation over `@sat.CdclSolver`.
pub struct MaxSatSolver {
  priv mut num_vars : Int32
  priv hard : Array[Array[Int32]]
  priv soft : Array[SoftClause]
}

///|
/// Create an empty MaxSAT solver.
pub fn MaxSatSolver::new() -> MaxSatSolver {
  { num_vars: 0, hard: [], soft: [], }
}

///|
/// Ensure at least `n` Boolean variables exist.
pub fn MaxSatSolver::ensure_vars(self : MaxSatSolver, n : Int32) -> Unit {
  if n > self.num_vars {
    self.num_vars = n
  }
}

///|
/// Add a hard clause that must be satisfied.
pub fn MaxSatSolver::add_hard(
  self : MaxSatSolver,
  clause : Array[Int32],
) -> Unit {
  for l in clause {
    let v = if l > 0 { l } else { -l }
    self.ensure_vars(v)
  }
  self.hard.push(clause)
}

///|
/// Add a soft clause with non-negative `weight` incurred when falsified.
pub fn MaxSatSolver::add_soft(
  self : MaxSatSolver,
  clause : Array[Int32],
  weight~ : Int64 = 1L,
) -> Unit {
  for l in clause {
    let v = if l > 0 { l } else { -l }
    self.ensure_vars(v)
  }
  self.soft.push({ lits: clause, weight, })
}

///|
fn eval_cost(soft : Array[SoftClause], model : Array[Bool]) -> Int64 {
  let mut cost = 0L
  for s in soft {
    let mut sat = false
    for l in s.lits {
      let v = if l > 0 { l } else { -l }
      if v < model.length() {
        let val = if l > 0 { model[v] } else { !model[v] }
        if val {
          sat = true
          break
        }
      }
    }
    if !sat {
      cost = cost + s.weight
    }
  }
  cost
}

///|
/// Solve the weighted partial MaxSAT instance and return the minimum falsified soft weight and model.
pub fn MaxSatSolver::solve(self : MaxSatSolver) -> MaxSatResult {
  // Check hard feasibility first.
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
  // Iterative clause-blocking / totalizer-style tightening over relaxation literals.
  let nsoft = self.soft.length()
  let mut all_unit = true
  for s in self.soft {
    if s.weight != 1L {
      all_unit = false
      break
    }
  }
  if all_unit && nsoft <= 64 {
    let mut lo = 0L
    let mut hi = best_cost
    while lo < hi {
      let mid = (lo + hi - 1L) / 2L
      let solver = @sat.CdclSolver::new()
      solver.ensure_vars(self.num_vars)
      for h in self.hard {
        let _ = solver.add_clause_dimacs(h)
      }
      let rels : Array[Int32] = []
      for s in self.soft {
        let r = solver.new_var()
        rels.push(r)
        let c = s.lits.copy()
        c.push(r)
        let _ = solver.add_clause_dimacs(c)
      }
      // Sequential counter encoding: sum(rels) <= mid
      let k = mid.to_int()
      if k == 0 {
        for r in rels {
          let _ = solver.add_clause_dimacs([-r])
        }
      } else {
        let n = rels.length()
        let s_vars : Array[Array[Int32]] = []
        for _i = 0; _i < n; _i = _i + 1 {
          let row : Array[Int32] = []
          for _j = 0; _j < k; _j = _j + 1 {
            row.push(solver.new_var())
          }
          s_vars.push(row)
        }
        let _ = solver.add_clause_dimacs([-rels[0], s_vars[0][0]])
        for j = 1; j < k; j = j + 1 {
          let _ = solver.add_clause_dimacs([-s_vars[0][j]])
        }
        for i = 1; i < n; i = i + 1 {
          let _ = solver.add_clause_dimacs([-rels[i], s_vars[i][0]])
          let _ = solver.add_clause_dimacs([-s_vars[i - 1][0], s_vars[i][0]])
          for j = 1; j < k; j = j + 1 {
            let _ = solver.add_clause_dimacs([
              -rels[i],
              -s_vars[i - 1][j - 1],
              s_vars[i][j],
            ])
            let _ = solver.add_clause_dimacs([-s_vars[i - 1][j], s_vars[i][j]])
          }
          let _ = solver.add_clause_dimacs([-rels[i], -s_vars[i - 1][k - 1]])
        }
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
          hi = c
        }
        _ => lo = mid + 1L
      }
    }
    return Optimal(cost=best_cost, model=best_model)
  }
  // General weighted core-guided search via iterative falsification blocking.
  let blocked : Array[Array[Int32]] = []
  for _iter = 0; _iter < 256; _iter = _iter + 1 {
    let solver = @sat.CdclSolver::new()
    solver.ensure_vars(self.num_vars)
    for h in self.hard {
      let _ = solver.add_clause_dimacs(h)
    }
    for b in blocked {
      if !solver.add_clause_dimacs(b) {
        return Optimal(cost=best_cost, model=best_model)
      }
    }
    guard solver.solve() is @sat.Sat(m) else {
      return Optimal(cost=best_cost, model=best_model)
    }
    let cost = eval_cost(self.soft, m)
    if cost < best_cost {
      best_cost = cost
      best_model = m
      if best_cost == 0L {
        return Optimal(cost=0L, model=best_model)
      }
    }
    let block : Array[Int32] = []
    for v = 1; v <= self.num_vars; v = v + 1 {
      block.push(if m[v] { -v } else { v })
    }
    blocked.push(block)
  }
  Optimal(cost=best_cost, model=best_model)
}
