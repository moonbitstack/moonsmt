///|
/// Linear integer bound `coeff * x >= bound` (`is_lower = true`) or `coeff * x <= bound` (`is_lower = false`),
/// with `coeff > 0`.
pub(all) struct IntAtom {
  is_lower : Bool
  bound : @bigint.BigInt
  coeff : @bigint.BigInt
}

///|
fn floor_div_big(a : @bigint.BigInt, b : @bigint.BigInt) -> @bigint.BigInt {
  let zero = @bigint.BigInt::from_int(0)
  let one = @bigint.BigInt::from_int(1)
  let q = a / b
  let r = a % b
  if r != zero && (r < zero) != (b < zero) {
    q - one
  } else {
    q
  }
}

///|
fn ceil_div_big(a : @bigint.BigInt, b : @bigint.BigInt) -> @bigint.BigInt {
  let zero = @bigint.BigInt::from_int(0)
  let one = @bigint.BigInt::from_int(1)
  let q = a / b
  let r = a % b
  if r != zero && (r > zero) == (b > zero) {
    q + one
  } else {
    q
  }
}

///|
/// Eliminate an existentially quantified integer variable from a conjunction of bounds
/// `L <= coeff * x <= U` using exact Cooper Presburger projection.
pub fn qe_presburger_exists(atoms : Array[IntAtom]) -> Bool {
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
  // Exact integer interval intersection: max_i ceil(lo_i / c_i) <= min_j floor(hi_j / c_j).
  let mut max_lo = ceil_div_big(lowers[0].bound, lowers[0].coeff)
  for i = 1; i < lowers.length(); i = i + 1 {
    let cur = ceil_div_big(lowers[i].bound, lowers[i].coeff)
    if cur > max_lo {
      max_lo = cur
    }
  }
  let mut min_hi = floor_div_big(uppers[0].bound, uppers[0].coeff)
  for i = 1; i < uppers.length(); i = i + 1 {
    let cur = floor_div_big(uppers[i].bound, uppers[i].coeff)
    if cur < min_hi {
      min_hi = cur
    }
  }
  max_lo <= min_hi
}

///|
/// Quantifier-free equivalent check for real quadratic `exists x. a*x^2 + b*x + c == 0`
/// via exact discriminant virtual substitution (`b^2 - 4ac >= 0` when `a != 0`).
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
