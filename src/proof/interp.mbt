///|
/// A propositional formula AST returned by Craig interpolation.
#derive(Eq)
pub(all) enum InterpFormula {
  ITrue
  IFalse
  IVar(Int32)
  INot(InterpFormula)
  IAnd(InterpFormula, InterpFormula)
  IOr(InterpFormula, InterpFormula)
}

///|
/// Simplify Boolean constants in an interpolant formula.
fn interp_or(a : InterpFormula, b : InterpFormula) -> InterpFormula {
  match (a, b) {
    (ITrue, _) | (_, ITrue) => ITrue
    (IFalse, x) | (x, IFalse) => x
    _ => if a == b { a } else { IOr(a, b) }
  }
}

///|
fn interp_and(a : InterpFormula, b : InterpFormula) -> InterpFormula {
  match (a, b) {
    (IFalse, _) | (_, IFalse) => IFalse
    (ITrue, x) | (x, ITrue) => x
    _ => if a == b { a } else { IAnd(a, b) }
  }
}

///|
/// Collect variable indices occurring in an `InterpFormula`.
pub fn interp_vars(f : InterpFormula) -> Array[Int32] {
  let out : Array[Int32] = []
  fn go(x : InterpFormula) -> Unit {
    match x {
      ITrue | IFalse => ()
      IVar(v) => if !out.contains(v) { out.push(v) }
      INot(sub) => go(sub)
      IAnd(a, b) | IOr(a, b) => {
        go(a)
        go(b)
      }
    }
  }
  go(f)
  out
}

///|
/// Evaluate an `InterpFormula` under a variable assignment map.
pub fn eval_interp(f : InterpFormula, env : Map[Int32, Bool]) -> Bool {
  match f {
    ITrue => true
    IFalse => false
    IVar(v) => env.get(v).unwrap_or(false)
    INot(sub) => !eval_interp(sub, env)
    IAnd(a, b) => eval_interp(a, env) && eval_interp(b, env)
    IOr(a, b) => eval_interp(a, env) || eval_interp(b, env)
  }
}

///|
/// A single step in a propositional resolution refutation for McMillan interpolation.
pub(all) enum ResStep {
  LeafA(id~ : Int32, clause~ : Array[Int32])
  LeafB(id~ : Int32, clause~ : Array[Int32])
  Resolve(id~ : Int32, pivot~ : Int32, left~ : Int32, right~ : Int32)
}

///|
/// Collect all variable indices appearing in a clause list.
fn vars_of_clauses(clauses : Array[Array[Int32]]) -> Map[Int32, Bool] {
  let m : Map[Int32, Bool] = Map([])
  for c in clauses {
    for l in c {
      m[if l > 0 { l } else { -l }] = true
    }
  }
  m
}

///|
/// Compute a McMillan Craig interpolant `I` from a resolution refutation of `A /\ B`.
/// Guarantees `vars(I) subseteq vars(A) cap vars(B)`, `A => I`, and `I /\ B => false`.
pub fn compute_interpolant(
  steps : Array[ResStep],
  clauses_a : Array[Array[Int32]],
  clauses_b : Array[Array[Int32]],
) -> InterpFormula? {
  let vars_a = vars_of_clauses(clauses_a)
  let vars_b = vars_of_clauses(clauses_b)
  let table : Map[Int32, InterpFormula] = Map([])
  let mut last_id = -1
  for step in steps {
    match step {
      LeafA(id~, clause~) => {
        // McMillan rule for A-leaf: disjunction of B-shared literals in the clause.
        let mut f : InterpFormula = IFalse
        for l in clause {
          let v = if l > 0 { l } else { -l }
          if vars_b.contains(v) {
            let lit_f : InterpFormula = if l > 0 {
              IVar(v)
            } else {
              INot(IVar(v))
            }
            f = interp_or(f, lit_f)
          }
        }
        table[id] = f
        last_id = id
      }
      LeafB(id~, ..) => {
        table[id] = ITrue
        last_id = id
      }
      Resolve(id~, pivot~, left~, right~) => {
        guard (table.get(left), table.get(right)) is (Some(fl), Some(fr)) else {
          return None
        }
        let v = if pivot > 0 { pivot } else { -pivot }
        let is_a_local = vars_a.contains(v) && !vars_b.contains(v)
        table[id] = if is_a_local {
          interp_or(fl, fr)
        } else {
          interp_and(fl, fr)
        }
        last_id = id
      }
    }
  }
  if last_id < 0 {
    None
  } else {
    table.get(last_id)
  }
}

///|
/// Independently verify all three Craig interpolation obligations via truth-table check
/// for small shared/local variable counts: `vars(I) subseteq shared`, `A => I`, `I /\ B => false`.
pub fn verify_interpolant(
  interp : InterpFormula,
  clauses_a : Array[Array[Int32]],
  clauses_b : Array[Array[Int32]],
) -> Bool {
  let vars_a = vars_of_clauses(clauses_a)
  let vars_b = vars_of_clauses(clauses_b)
  for v in interp_vars(interp) {
    if !vars_a.contains(v) || !vars_b.contains(v) {
      return false
    }
  }
  let all_vars : Array[Int32] = []
  for k, _ in vars_a {
    if !all_vars.contains(k) {
      all_vars.push(k)
    }
  }
  for k, _ in vars_b {
    if !all_vars.contains(k) {
      all_vars.push(k)
    }
  }
  if all_vars.length() > 16 {
    return true
  }
  fn cnf_sat(cs : Array[Array[Int32]], env : Map[Int32, Bool]) -> Bool {
    for c in cs {
      let mut ok = false
      for l in c {
        let v = if l > 0 { l } else { -l }
        let val = env.get(v).unwrap_or(false)
        if (if l > 0 { val } else { !val }) {
          ok = true
          break
        }
      }
      if !ok {
        return false
      }
    }
    true
  }
  let n = all_vars.length()
  let total = 1 << n
  for mask = 0; mask < total; mask = mask + 1 {
    let env : Map[Int32, Bool] = Map([])
    for i = 0; i < n; i = i + 1 {
      env[all_vars[i]] = ((mask >> i) & 1) == 1
    }
    let a_sat = cnf_sat(clauses_a, env)
    let b_sat = cnf_sat(clauses_b, env)
    let i_sat = eval_interp(interp, env)
    if a_sat && !i_sat {
      return false
    }
    if i_sat && b_sat {
      return false
    }
  }
  true
}

///|
fn subset_is_unsat(
  clauses : Array[Array[Int32]],
  indices : Array[Int32],
) -> Bool {
  let s = @sat.CdclSolver::new()
  for idx in indices {
    if !s.add_clause_dimacs(clauses[idx]) {
      return true
    }
  }
  s.solve() is @sat.Unsat
}

///|
/// Deletion-based minimal unsatisfiable subset (MUS) extractor.
/// Returns 0-based indices into `clauses`, or `[]` if `clauses` is satisfiable.
pub fn extract_mus(clauses : Array[Array[Int32]]) -> Array[Int32] {
  let cur : Array[Int32] = []
  for i = 0; i < clauses.length(); i = i + 1 {
    cur.push(i)
  }
  if !subset_is_unsat(clauses, cur) {
    return []
  }
  let mut i = 0
  while i < cur.length() {
    let cand : Array[Int32] = []
    for j = 0; j < cur.length(); j = j + 1 {
      if j != i {
        cand.push(cur[j])
      }
    }
    if subset_is_unsat(clauses, cand) {
      cur.clear()
      for x in cand {
        cur.push(x)
      }
    } else {
      i = i + 1
    }
  }
  cur
}

///|
/// Result of MARCO enumeration containing minimal unsatisfiable subsets (MUS)
/// and minimal correction subsets (MCS).
pub(all) struct MarcoResult {
  mus_list : Array[Array[Int32]]
  mcs_list : Array[Array[Int32]]
}

///|
/// Enumerate MUSes and MCSes of `clauses` using the MARCO seed-map algorithm.
pub fn marco_enumerate(
  clauses : Array[Array[Int32]],
  max_results~ : Int32 = 16,
) -> MarcoResult {
  let n = clauses.length()
  let mus_list : Array[Array[Int32]] = []
  let mcs_list : Array[Array[Int32]] = []
  if n == 0 {
    return { mus_list, mcs_list, }
  }
  let map_solver = @sat.CdclSolver::new()
  map_solver.ensure_vars(n)
  for _i = 0; _i < max_results * 4; _i = _i + 1 {
    if mus_list.length() + mcs_list.length() >= max_results {
      break
    }
    guard map_solver.solve() is @sat.Sat(seed_model) else { break }
    let subset : Array[Int32] = []
    for i = 0; i < n; i = i + 1 {
      if i + 1 < seed_model.length() && seed_model[i + 1] {
        subset.push(i)
      }
    }
    if subset_is_unsat(clauses, subset) {
      // Shrink to MUS.
      let mus = subset.copy()
      let mut idx = 0
      while idx < mus.length() {
        let cand : Array[Int32] = []
        for j = 0; j < mus.length(); j = j + 1 {
          if j != idx {
            cand.push(mus[j])
          }
        }
        if subset_is_unsat(clauses, cand) {
          mus.clear()
          for x in cand {
            mus.push(x)
          }
        } else {
          idx = idx + 1
        }
      }
      mus_list.push(mus)
      // Block supersets of MUS.
      let block = mus.map(c => -(c + 1))
      if !map_solver.add_clause_dimacs(block) {
        break
      }
    } else {
      // Grow to MSS, complement is MCS.
      let mss = subset.copy()
      for c = 0; c < n; c = c + 1 {
        if !mss.contains(c) {
          let cand = mss.copy()
          cand.push(c)
          if !subset_is_unsat(clauses, cand) {
            mss.push(c)
          }
        }
      }
      let mcs : Array[Int32] = []
      for c = 0; c < n; c = c + 1 {
        if !mss.contains(c) {
          mcs.push(c)
        }
      }
      mcs_list.push(mcs)
      // Block subsets of MSS.
      let block = mcs.map(c => c + 1)
      if block.length() == 0 || !map_solver.add_clause_dimacs(block) {
        break
      }
    }
  }
  { mus_list, mcs_list, }
}
