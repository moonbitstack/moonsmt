///|
/// A weighted soft clause in a partial weighted MaxSAT instance.
pub(all) struct SoftClause {
  lits : Array[Int32]
  weight : Int64
}

///|
/// Outcome of `MaxSatSolver::solve`, `Rc2Solver::solve`, or `FuMalikSolver::solve`.
pub(all) enum MaxSatResult {
  Optimal(cost~ : Int64, model~ : Array[Bool])
  Unsat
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
/// Encode `sum(lits) <= bound` using an Iterative Totalizer tree into `solver`.
/// Returns `false` if a level-0 contradiction is immediately detected.
pub fn encode_at_most_k(
  solver : @sat.CdclSolver,
  lits : Array[Int32],
  bound : Int32,
) -> Bool {
  if bound < 0 {
    return solver.add_clause_dimacs([])
  }
  if bound >= lits.length() {
    return true
  }
  if bound == 0 {
    for l in lits {
      if !solver.add_clause_dimacs([-l]) {
        return false
      }
    }
    return true
  }
  let mut ok = true
  fn merge(left : Array[Int32], right : Array[Int32]) -> Array[Int32] {
    let limit = if left.length() + right.length() < bound + 1 {
      left.length() + right.length()
    } else {
      bound + 1
    }
    let out : Array[Int32] = []
    for _i = 0; _i < limit; _i = _i + 1 {
      out.push(solver.new_var())
    }
    for i = 0; i < left.length() && i < limit; i = i + 1 {
      if !solver.add_clause_dimacs([-left[i], out[i]]) {
        ok = false
      }
    }
    for j = 0; j < right.length() && j < limit; j = j + 1 {
      if !solver.add_clause_dimacs([-right[j], out[j]]) {
        ok = false
      }
    }
    for i = 0; i < left.length(); i = i + 1 {
      for j = 0; j < right.length(); j = j + 1 {
        let s = i + j + 1
        if s < limit {
          if !solver.add_clause_dimacs([-left[i], -right[j], out[s]]) {
            ok = false
          }
        }
      }
    }
    out
  }
  let mut level : Array[Array[Int32]] = lits.map(l => [l])
  while level.length() > 1 && ok {
    let next : Array[Array[Int32]] = []
    let mut i = 0
    while i + 1 < level.length() {
      next.push(merge(level[i], level[i + 1]))
      i = i + 2
    }
    if i < level.length() {
      next.push(level[i])
    }
    level = next
  }
  if !ok {
    return false
  }
  let root = level[0]
  if bound < root.length() {
    if !solver.add_clause_dimacs([-root[bound]]) {
      return false
    }
  }
  ok
}

///|
/// Core-guided Fu-Malik unweighted MaxSAT solver over `@sat.CdclSolver`.
struct FuMalikSolver {
  mut num_vars : Int32
  hard : Array[Array[Int32]]
  soft : Array[Array[Int32]]
}

///|
/// Create an empty Fu-Malik MaxSAT solver.
pub fn FuMalikSolver::new() -> FuMalikSolver {
  { num_vars: 0, hard: [], soft: [], }
}

///|
/// Add a hard clause.
pub fn FuMalikSolver::add_hard(
  self : FuMalikSolver,
  clause : Array[Int32],
) -> Unit {
  for l in clause {
    let v = if l > 0 { l } else { -l }
    if v > self.num_vars {
      self.num_vars = v
    }
  }
  self.hard.push(clause)
}

///|
/// Add an unweighted soft clause (weight = 1).
pub fn FuMalikSolver::add_soft(
  self : FuMalikSolver,
  clause : Array[Int32],
) -> Unit {
  for l in clause {
    let v = if l > 0 { l } else { -l }
    if v > self.num_vars {
      self.num_vars = v
    }
  }
  self.soft.push(clause)
}

///|
/// Solve the unweighted partial MaxSAT instance via Iterative Totalizer bound search.
pub fn FuMalikSolver::solve(self : FuMalikSolver) -> MaxSatResult {
  let rc = Rc2Solver::new()
  rc.ensure_vars(self.num_vars)
  for h in self.hard {
    rc.add_hard(h)
  }
  for s in self.soft {
    rc.add_soft(s, weight=1L)
  }
  rc.solve()
}
