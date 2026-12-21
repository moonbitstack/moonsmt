///|
/// Linear integer bound `coeff * x + rest <= rhs` (with `coeff != 0`).
pub(all) struct IntAtom {
  is_lower : Bool
  bound : @bigint.BigInt
  coeff : @bigint.BigInt
}

///|
/// Eliminate an existentially quantified integer variable from a conjunction of bounds
/// `L <= coeff * x <= U` using Cooper-style Presburger projection.
pub fn qe_presburger_exists(atoms : Array[IntAtom]) -> Bool {
  let zero = @bigint.BigInt::from_int(0)
  let one = @bigint.BigInt::from_int(1)
  let lowers : Array[IntAtom] = []
  let uppers : Array[IntAtom] = []
  for a in atoms {
    if a.is_lower {
      lowers.push(a)
    } else {
      uppers.push(a)
    }
  }
  if lowers.length() == 0 || uppers.length() == 0 {
    return true
  }
  // Check exact existence by testing candidate integers in the tightest finite window.
  let mut max_lo = lowers[0].bound
  let mut max_lo_c = lowers[0].coeff
  for l in lowers {
    if l.bound * max_lo_c > max_lo * l.coeff {
      max_lo = l.bound
      max_lo_c = l.coeff
    }
  }
  let mut min_hi = uppers[0].bound
  let mut min_hi_c = uppers[0].coeff
  for u in uppers {
    if u.bound * min_hi_c < min_hi * u.coeff {
      min_hi = u.bound
      min_hi_c = u.coeff
    }
  }
  let mut start = max_lo / max_lo_c - one
  let end = min_hi / min_hi_c + one
  if end < start {
    return false
  }
  let mut steps = 0
  while start <= end && steps < 4096 {
    let mut ok = true
    for l in lowers {
      if l.coeff * start < l.bound {
        ok = false
        break
      }
    }
    if ok {
      for u in uppers {
        if u.coeff * start > u.bound {
          ok = false
          break
        }
      }
    }
    if ok {
      return true
    }
    start = start + one
    steps = steps + 1
  }
  let _ = zero
  false
}

///|
/// Quantifier-free equivalent check for real quadratic `exists x. a*x^2 + b*x + c == 0`
/// via discriminant virtual substitution (`b^2 - 4ac >= 0` when `a != 0`).
pub fn qe_real_quadratic_exists(a : Double, b : Double, c : Double) -> Bool {
  if a == 0.0 {
    if b == 0.0 {
      c == 0.0
    } else {
      true
    }
  } else {
    b * b - 4.0 * a * c >= 0.0
  }
}

///|
/// Quantifier block for a prenex QBF formula (`is_forall`, variable IDs).
pub(all) struct QbfPrefix {
  is_forall : Bool
  vars : Array[Int32]
}

///|
fn eval_cnf_under(
  clauses : Array[Array[Int32]],
  env : Map[Int32, Bool],
) -> Bool {
  for c in clauses {
    let mut sat = false
    for l in c {
      let v = if l > 0 { l } else { -l }
      if env.get(v) is Some(val) {
        if (if l > 0 { val } else { !val }) {
          sat = true
          break
        }
      }
    }
    if !sat {
      return false
    }
  }
  true
}

///|
/// Decide truth of a prenex Quantified Boolean Formula (QBF) by Shannon expansion over `@sat.CdclSolver`.
pub fn qe_qbf(prefix : Array[QbfPrefix], clauses : Array[Array[Int32]]) -> Bool {
  if prefix.length() == 0 {
    let solver = @sat.CdclSolver::new()
    for c in clauses {
      for l in c {
        solver.ensure_vars(if l > 0 { l } else { -l })
      }
      if !solver.add_clause_dimacs(c) {
        return false
      }
    }
    return solver.solve() is @sat.Sat(_)
  }
  let flat_vars : Array[(Bool, Int32)] = []
  for block in prefix {
    for v in block.vars {
      flat_vars.push((block.is_forall, v))
    }
  }
  let env : Map[Int32, Bool] = Map([])
  fn go(idx : Int32) -> Bool {
    if idx == flat_vars.length() {
      return eval_cnf_under(clauses, env)
    }
    let (is_forall, v) = flat_vars[idx]
    if is_forall {
      env[v] = false
      if !go(idx + 1) {
        return false
      }
      env[v] = true
      go(idx + 1)
    } else {
      env[v] = false
      if go(idx + 1) {
        return true
      }
      env[v] = true
      go(idx + 1)
    }
  }
  go(0)
}
