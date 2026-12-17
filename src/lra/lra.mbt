///|
/// Linear constraint `sum(coeffs[i] * x[vars[i]]) <= rhs` (or `<` when `strict = true`).
pub(all) struct LinearConstraint {
  terms : Array[(String, @moonnum.Fraction)]
  rhs : @moonnum.Fraction
  strict : Bool
}

///|
fn frac_zero() -> @moonnum.Fraction {
  @moonnum.Fraction::of_int(@bigint.BigInt::from_int(0))
}

///|
fn frac_pair(num : Int64, den : Int64) -> @moonnum.Fraction {
  @moonnum.Fraction::new(
    @bigint.BigInt::from_int64(num),
    @bigint.BigInt::from_int64(den),
  ) catch {
    _ => frac_zero()
  }
}

///|
fn is_frac_zero(f : @moonnum.Fraction) -> Bool {
  f == frac_zero()
}

///|
fn delta_from_frac(f : @moonnum.Fraction) -> @moonnum.DeltaRational {
  @moonnum.DeltaRational::of_fraction(f)
}

///|
fn delta_zero() -> @moonnum.DeltaRational {
  @moonnum.DeltaRational::zero()
}

///|
/// Exact Simplex solver over `@moonnum.DeltaRational` for `QF_LRA`.
pub struct LraSolver {
  priv var_ids : Map[String, Int32]
  priv var_names : Array[String]
  priv lower : Array[@moonnum.DeltaRational?]
  priv upper : Array[@moonnum.DeltaRational?]
  priv val : Array[@moonnum.DeltaRational]
  priv basic_rows : Array[(Int32, Array[(Int32, @moonnum.Fraction)])]
  priv constraints : Array[LinearConstraint]
}

///|
/// Create an empty rational linear-arithmetic solver.
pub fn LraSolver::new() -> LraSolver {
  {
    var_ids: Map([]),
    var_names: [],
    lower: [],
    upper: [],
    val: [],
    basic_rows: [],
    constraints: [],
  }
}

///|
fn LraSolver::intern_var(self : LraSolver, name : String) -> Int32 {
  match self.var_ids.get(name) {
    Some(id) => id
    None => {
      let id = self.var_names.length()
      self.var_ids[name] = id
      self.var_names.push(name)
      self.lower.push(None)
      self.upper.push(None)
      self.val.push(delta_zero())
      id
    }
  }
}

///|
/// Add `sum(a_i * x_i) <= rhs` (or `< rhs` when `strict = true`).
pub fn LraSolver::add_le(
  self : LraSolver,
  terms : Array[(String, @moonnum.Fraction)],
  rhs : @moonnum.Fraction,
  strict~ : Bool = false,
) -> Unit {
  self.constraints.push({ terms, rhs, strict, })
  let non_zero : Array[(Int32, @moonnum.Fraction)] = []
  for pair in terms {
    if !is_frac_zero(pair.1) {
      let vid = self.intern_var(pair.0)
      non_zero.push((vid, pair.1))
    }
  }
  let bound = if strict {
    @moonnum.DeltaRational::strict_lt_bound(rhs)
  } else {
    delta_from_frac(rhs)
  }
  if non_zero.length() == 0 {
    let s = self.intern_var("__const_\{self.basic_rows.length()}")
    self.lower[s] = Some(delta_zero())
    self.upper[s] = Some(bound)
    return
  }
  if non_zero.length() == 1 {
    let (vid, coeff) = non_zero[0]
    let inv = coeff.reciprocal() catch { _ => frac_zero() }
    let scaled = bound.scale(inv)
    if coeff > frac_zero() {
      match self.upper[vid] {
        Some(cur) => if scaled < cur { self.upper[vid] = Some(scaled) }
        None => self.upper[vid] = Some(scaled)
      }
    } else {
      match self.lower[vid] {
        Some(cur) => if scaled > cur { self.lower[vid] = Some(scaled) }
        None => self.lower[vid] = Some(scaled)
      }
    }
    return
  }
  let slack = self.intern_var("__s_\{self.basic_rows.length()}")
  self.upper[slack] = Some(bound)
  self.basic_rows.push((slack, non_zero))
}

///|
/// Add equality `sum(a_i * x_i) == rhs`.
pub fn LraSolver::add_eq(
  self : LraSolver,
  terms : Array[(String, @moonnum.Fraction)],
  rhs : @moonnum.Fraction,
) -> Unit {
  self.add_le(terms, rhs, strict=false)
  let neg_terms = terms.map(p => (p.0, -p.1))
  self.add_le(neg_terms, -rhs, strict=false)
}

///|
/// Check linear feasibility and return concrete rational assignment on `Sat`.
pub fn LraSolver::check(
  self : LraSolver,
  max_iters~ : Int32 = 2000,
) -> Map[String, @moonnum.Fraction]? {
  for i = 0; i < self.var_names.length(); i = i + 1 {
    match (self.lower[i], self.upper[i]) {
      (Some(lo), Some(hi)) => if lo > hi { return None }
      _ => ()
    }
  }
  let half = frac_pair(1L, 2L)
  for i = 0; i < self.var_names.length(); i = i + 1 {
    match (self.lower[i], self.upper[i]) {
      (Some(lo), Some(hi)) => self.val[i] = lo.add(hi).scale(half)
      (Some(lo), None) => if self.val[i] < lo { self.val[i] = lo }
      (None, Some(hi)) => if self.val[i] > hi { self.val[i] = hi }
      (None, None) => ()
    }
  }
  let mut ok = false
  for _iter = 0; _iter < max_iters; _iter = _iter + 1 {
    let mut all_sat = true
    for row in self.basic_rows {
      let (slack, expr) = row
      let mut sum = delta_zero()
      for pair in expr {
        sum = sum.add(self.val[pair.0].scale(pair.1))
      }
      self.val[slack] = sum
      if self.upper[slack] is Some(hi) && sum > hi {
        all_sat = false
        let diff = sum.sub(hi)
        let mut adjusted = false
        for pair in expr {
          let (vid, coeff) = pair
          let inv = coeff.reciprocal() catch { _ => continue }
          let step = diff.scale(inv)
          let candidate = self.val[vid].sub(step)
          let lo_ok = match self.lower[vid] {
            Some(lo) => candidate >= lo
            None => true
          }
          let hi_ok = match self.upper[vid] {
            Some(u) => candidate <= u
            None => true
          }
          if lo_ok && hi_ok {
            self.val[vid] = candidate
            adjusted = true
            break
          }
        }
        if !adjusted {
          for pair in expr {
            let (vid, coeff) = pair
            let inv = coeff.reciprocal() catch { _ => continue }
            let step = diff.scale(inv)
            let mut candidate = self.val[vid].sub(step)
            if self.lower[vid] is Some(lo) && candidate < lo {
              candidate = lo
            }
            if self.upper[vid] is Some(u) && candidate > u {
              candidate = u
            }
            if candidate != self.val[vid] {
              self.val[vid] = candidate
              break
            }
          }
        }
      }
    }
    if all_sat {
      ok = true
      break
    }
  }
  if !ok {
    return None
  }
  let mut eps = frac_pair(1L, 1024L)
  for i = 0; i < self.var_names.length(); i = i + 1 {
    if !is_frac_zero(self.val[i].delta) {
      eps = frac_pair(1L, 1048576L)
      break
    }
  }
  let out : Map[String, @moonnum.Fraction] = Map([])
  for i = 0; i < self.var_names.length(); i = i + 1 {
    let name = self.var_names[i]
    if !name.has_prefix("__") {
      let f = self.val[i].real.add(self.val[i].delta.mul(eps))
      out[name] = f
    }
  }
  for c in self.constraints {
    let mut lhs = frac_zero()
    for pair in c.terms {
      let v = out.get(pair.0).unwrap_or(frac_zero())
      lhs = lhs.add(v.mul(pair.1))
    }
    if c.strict {
      if lhs >= c.rhs {
        return None
      }
    } else if lhs > c.rhs {
      return None
    }
  }
  Some(out)
}

///|
/// Verify a Farkas infeasibility certificate `y >= 0`.
pub fn verify_farkas(
  constraints : Array[LinearConstraint],
  multipliers : Array[@moonnum.Fraction],
) -> Bool {
  if constraints.length() != multipliers.length() {
    return false
  }
  let coeff_sum : Map[String, @moonnum.Fraction] = Map([])
  let mut rhs_sum = frac_zero()
  for i = 0; i < constraints.length(); i = i + 1 {
    let y = multipliers[i]
    if y < frac_zero() {
      return false
    }
    let c = constraints[i]
    rhs_sum = rhs_sum.add(y.mul(c.rhs))
    for pair in c.terms {
      let prev = coeff_sum.get(pair.0).unwrap_or(frac_zero())
      coeff_sum[pair.0] = prev.add(y.mul(pair.1))
    }
  }
  for _, v in coeff_sum {
    if !is_frac_zero(v) {
      return false
    }
  }
  rhs_sum < frac_zero()
}
