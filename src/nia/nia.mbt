///|
/// A nonlinear integer monomial product `coeff * prod(vars)`.
pub(all) struct NiaMonomial {
  coeff : @bigint.BigInt
  vars : Array[String]
}

///|
/// Nonlinear integer polynomial constraint `sum(monomials) <= rhs` (or `==` when `is_eq = true`).
pub(all) struct NiaConstraint {
  terms : Array[NiaMonomial]
  rhs : @bigint.BigInt
  is_eq : Bool
}

///|
/// Evaluate a nonlinear integer constraint under concrete assignment `env`.
pub fn eval_nia_constraint(
  c : NiaConstraint,
  env : Map[String, @bigint.BigInt],
) -> Bool {
  let zero = @bigint.BigInt::from_int(0)
  let one = @bigint.BigInt::from_int(1)
  let mut sum = zero
  for m in c.terms {
    let mut prod = m.coeff
    for v in m.vars {
      prod = prod * env.get(v).unwrap_or(zero)
    }
    sum = sum + prod
  }
  let _ = one
  if c.is_eq {
    sum == c.rhs
  } else {
    sum <= c.rhs
  }
}

///|
/// Nonlinear integer arithmetic solver combining linear relaxation cuts via `@lia.LiaSolver`
/// and bounded integer local search with exact validation.
pub struct NiaSolver {
  priv constraints : Array[NiaConstraint]
  priv vars : Array[String]
  priv var_set : Map[String, Bool]
  priv lo_bounds : Map[String, @bigint.BigInt]
  priv hi_bounds : Map[String, @bigint.BigInt]
}

///|
/// Create an empty `NiaSolver`.
pub fn NiaSolver::new() -> NiaSolver {
  {
    constraints: [],
    vars: [],
    var_set: Map([]),
    lo_bounds: Map([]),
    hi_bounds: Map([]),
  }
}

///|
fn NiaSolver::reg_var(self : NiaSolver, name : String) -> Unit {
  if !self.var_set.contains(name) {
    self.var_set[name] = true
    self.vars.push(name)
  }
}

///|
/// Assert a nonlinear integer inequality or equality constraint.
pub fn NiaSolver::add(self : NiaSolver, c : NiaConstraint) -> Unit {
  self.constraints.push(c)
  for m in c.terms {
    for v in m.vars {
      self.reg_var(v)
    }
  }
  // Extract direct single-variable bounds when available.
  if c.terms.length() == 1 && c.terms[0].vars.length() == 1 {
    let v = c.terms[0].vars[0]
    let k = c.terms[0].coeff
    let one = @bigint.BigInt::from_int(1)
    let neg_one = @bigint.BigInt::from_int(-1)
    if k == one {
      self.hi_bounds[v] = c.rhs
      if c.is_eq {
        self.lo_bounds[v] = c.rhs
      }
    } else if k == neg_one {
      self.lo_bounds[v] = -c.rhs
      if c.is_eq {
        self.hi_bounds[v] = -c.rhs
      }
    }
  }
}

///|
/// Search for an exact integer assignment satisfying all nonlinear constraints.
pub fn NiaSolver::check(
  self : NiaSolver,
  search_radius~ : Int32 = 8,
) -> Map[String, @bigint.BigInt]? {
  // Fast linear screening using only linear constraints.
  let lia = @lia.LiaSolver::new()
  let mut has_linear = false
  for c in self.constraints {
    let mut is_lin = true
    let lterms : Array[(String, @bigint.BigInt)] = []
    for m in c.terms {
      if m.vars.length() > 1 {
        is_lin = false
        break
      }
      if m.vars.length() == 1 {
        lterms.push((m.vars[0], m.coeff))
      }
    }
    if is_lin && lterms.length() > 0 {
      has_linear = true
      if c.is_eq {
        lia.add_eq(lterms, c.rhs)
      } else {
        lia.add_le(lterms, c.rhs)
      }
    }
  }
  if has_linear {
    match lia.check() {
      None => return None
      Some(lin_sol) => {
        let mut all_ok = true
        for c in self.constraints {
          if !eval_nia_constraint(c, lin_sol) {
            all_ok = false
            break
          }
        }
        if all_ok {
          return Some(lin_sol)
        }
      }
    }
  }
  // Bounded backtracking search over variables.
  let env : Map[String, @bigint.BigInt] = Map([])
  fn search(idx : Int32) -> Bool {
    if idx == self.vars.length() {
      for c in self.constraints {
        if !eval_nia_constraint(c, env) {
          return false
        }
      }
      return true
    }
    let v = self.vars[idx]
    let lo = match self.lo_bounds.get(v) {
      Some(b) => b.to_int()
      None => -search_radius
    }
    let hi = match self.hi_bounds.get(v) {
      Some(b) => b.to_int()
      None => search_radius
    }
    let lo_c = if lo < -search_radius { -search_radius } else { lo }
    let hi_c = if hi > search_radius { search_radius } else { hi }
    for val = lo_c; val <= hi_c; val = val + 1 {
      env[v] = @bigint.BigInt::from_int(val)
      if search(idx + 1) {
        return true
      }
    }
    false
  }
  if search(0) {
    Some(env)
  } else {
    None
  }
}
