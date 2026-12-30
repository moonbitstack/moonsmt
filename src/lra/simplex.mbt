///|
/// Exact Dutertre & de Moura Dual Simplex solver over `@moonnum.DeltaRational` for `QF_LRA`.
struct LraSolver {
  var_ids : Map[String, Int32]
  var_names : Array[String]
  lower : Array[@moonnum.DeltaRational?]
  upper : Array[@moonnum.DeltaRational?]
  lower_src : Array[Int32]
  upper_src : Array[Int32]
  val : Array[@moonnum.DeltaRational]
  is_basic : Array[Bool]
  basic_rows : Array[(Int32, Array[(Int32, @moonnum.Fraction)])]
  constraints : Array[LinearConstraint]
  mut last_farkas : Array[@moonnum.Fraction]
}

///|
/// Create an empty rational linear-arithmetic solver.
pub fn LraSolver::new() -> LraSolver {
  {
    var_ids: Map([]),
    var_names: [],
    lower: [],
    upper: [],
    lower_src: [],
    upper_src: [],
    val: [],
    is_basic: [],
    basic_rows: [],
    constraints: [],
    last_farkas: [],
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
      self.lower_src.push(-1)
      self.upper_src.push(-1)
      self.val.push(delta_zero())
      self.is_basic.push(false)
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
  let cidx = self.constraints.length()
  self.constraints.push({ terms, rhs, strict, })
  let non_zero : Array[(Int32, @moonnum.Fraction)] = []
  for pair in terms {
    if !is_frac_zero(pair.1) {
      non_zero.push((self.intern_var(pair.0), pair.1))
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
    self.lower_src[s] = cidx
    self.upper_src[s] = cidx
    return
  }
  if non_zero.length() == 1 {
    let (vid, coeff) = non_zero[0]
    let inv = coeff.reciprocal() catch { _ => frac_zero() }
    let scaled = bound.scale(inv)
    if coeff > frac_zero() {
      match self.upper[vid] {
        Some(cur) =>
          if scaled < cur {
            self.upper[vid] = Some(scaled)
            self.upper_src[vid] = cidx
          }
        None => {
          self.upper[vid] = Some(scaled)
          self.upper_src[vid] = cidx
        }
      }
    } else {
      match self.lower[vid] {
        Some(cur) =>
          if scaled > cur {
            self.lower[vid] = Some(scaled)
            self.lower_src[vid] = cidx
          }
        None => {
          self.lower[vid] = Some(scaled)
          self.lower_src[vid] = cidx
        }
      }
    }
    return
  }
  let slack = self.intern_var("__s_\{self.basic_rows.length()}")
  self.upper[slack] = Some(bound)
  self.upper_src[slack] = cidx
  self.is_basic[slack] = true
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
  self.add_le(terms.map(p => (p.0, -p.1)), -rhs, strict=false)
}

///|
/// Perform a single Dual Simplex pivot swapping basic variable `basic_var` (in `row_idx`)
/// with non-basic variable `enter_var` (having coefficient `coeff`).
fn LraSolver::pivot(
  self : LraSolver,
  row_idx : Int32,
  enter_var : Int32,
  coeff : @moonnum.Fraction,
) -> Unit {
  let (leave_var, old_expr) = self.basic_rows[row_idx]
  let inv = coeff.reciprocal() catch { _ => return }
  let new_expr : Array[(Int32, @moonnum.Fraction)] = [(leave_var, inv)]
  for pair in old_expr {
    if pair.0 != enter_var {
      new_expr.push((pair.0, -pair.1.mul(inv)))
    }
  }
  self.basic_rows[row_idx] = (enter_var, new_expr)
  self.is_basic[leave_var] = false
  self.is_basic[enter_var] = true
  // Substitute enter_var out of every other row.
  for r = 0; r < self.basic_rows.length(); r = r + 1 {
    if r == row_idx {
      continue
    }
    let (bvar, expr) = self.basic_rows[r]
    let mut found_coeff : @moonnum.Fraction? = None
    for pair in expr {
      if pair.0 == enter_var {
        found_coeff = Some(pair.1)
        break
      }
    }
    if found_coeff is Some(c_ent) {
      let acc : Map[Int32, @moonnum.Fraction] = Map([])
      for pair in expr {
        if pair.0 != enter_var {
          acc[pair.0] = acc.get(pair.0).unwrap_or(frac_zero()).add(pair.1)
        }
      }
      for pair in new_expr {
        let delta = pair.1.mul(c_ent)
        acc[pair.0] = acc.get(pair.0).unwrap_or(frac_zero()).add(delta)
      }
      let next : Array[(Int32, @moonnum.Fraction)] = []
      for k, v in acc {
        if !is_frac_zero(v) {
          next.push((k, v))
        }
      }
      self.basic_rows[r] = (bvar, next)
    }
  }
}

///|
/// Return the Farkas multiplier vector from the most recent unsatisfiable check.
pub fn LraSolver::farkas_certificate(
  self : LraSolver,
) -> Array[@moonnum.Fraction] {
  self.last_farkas.copy()
}

///|
/// Check linear feasibility using Dual Simplex with Bland's rule and return concrete rationals on `Sat`.
pub fn LraSolver::check(
  self : LraSolver,
  max_iters~ : Int32 = 2000,
) -> Map[String, @moonnum.Fraction]? {
  match self.check_with_farkas(max_iters~) {
    Sat(model) => Some(model)
    Unsat(_) => None
  }
}

///|
/// Check linear feasibility and automatically return a Farkas certificate on `Unsat`.
pub fn LraSolver::check_with_farkas(
  self : LraSolver,
  max_iters~ : Int32 = 2000,
) -> LraResult {
  self.last_farkas = []
  for i = 0; i < self.var_names.length(); i = i + 1 {
    match (self.lower[i], self.upper[i]) {
      (Some(lo), Some(hi)) =>
        if lo > hi {
          let mults = single_var_farkas(
            self.constraints,
            self.lower_src[i],
            self.upper_src[i],
          )
          self.last_farkas = mults
          return Unsat(multipliers=mults)
        }
      _ => ()
    }
  }
  // Initialize non-basic variables within their bounds.
  for i = 0; i < self.var_names.length(); i = i + 1 {
    if !self.is_basic[i] {
      match (self.lower[i], self.upper[i]) {
        (Some(lo), _) => if self.val[i] < lo { self.val[i] = lo }
        _ => ()
      }
      match self.upper[i] {
        Some(hi) => if self.val[i] > hi { self.val[i] = hi }
        None => ()
      }
    }
  }
  // Recompute basic variable values from non-basic assignments.
  let mut feasible = false
  for _iter = 0; _iter < max_iters; _iter = _iter + 1 {
    let mut bad_row = -1
    let mut bad_var = -1
    let mut need_inc = false
    for r = 0; r < self.basic_rows.length(); r = r + 1 {
      let (slack, expr) = self.basic_rows[r]
      let mut sum = delta_zero()
      for pair in expr {
        sum = sum.add(self.val[pair.0].scale(pair.1))
      }
      self.val[slack] = sum
      if self.lower[slack] is Some(lo) && sum < lo {
        bad_row = r
        bad_var = slack
        need_inc = true
        break
      }
      if self.upper[slack] is Some(hi) && sum > hi {
        bad_row = r
        bad_var = slack
        need_inc = false
        break
      }
    }
    if bad_row < 0 {
      feasible = true
      break
    }
    // Find entering non-basic variable (Bland's rule: lowest variable index).
    let expr = self.basic_rows[bad_row].1
    let mut enter_var = -1
    let mut enter_coeff = frac_zero()
    for pair in expr {
      let (vid, coeff) = pair
      let can_inc = match self.upper[vid] {
        Some(u) => self.val[vid] < u
        None => true
      }
      let can_dec = match self.lower[vid] {
        Some(l) => self.val[vid] > l
        None => true
      }
      let eligible = if need_inc {
        (coeff > frac_zero() && can_inc) || (coeff < frac_zero() && can_dec)
      } else {
        (coeff < frac_zero() && can_inc) || (coeff > frac_zero() && can_dec)
      }
      if eligible && (enter_var < 0 || vid < enter_var) {
        enter_var = vid
        enter_coeff = coeff
      }
    }
    if enter_var < 0 {
      let mults = Array::make(self.constraints.length(), frac_zero())
      if self.upper_src[bad_var] >= 0 {
        mults[self.upper_src[bad_var]] = frac_one()
      }
      self.last_farkas = mults
      return Unsat(multipliers=mults)
    }
    let target = if need_inc {
      self.lower[bad_var].unwrap()
    } else {
      self.upper[bad_var].unwrap()
    }
    let old_val = self.val[bad_var]
    self.val[bad_var] = target
    let inv = enter_coeff.reciprocal() catch { _ => frac_zero() }
    let delta_enter = target.sub(old_val).scale(inv)
    let new_enter = self.val[enter_var].add(delta_enter)
    // Check if entering variable stays within its own bounds; otherwise clamp and continue.
    let clamped = match (self.lower[enter_var], self.upper[enter_var]) {
      (Some(lo), _) if new_enter < lo => {
        self.val[enter_var] = lo
        true
      }
      (_, Some(hi)) if new_enter > hi => {
        self.val[enter_var] = hi
        true
      }
      _ => false
    }
    if !clamped {
      self.val[enter_var] = new_enter
      self.pivot(bad_row, enter_var, enter_coeff)
    }
  }
  if !feasible {
    return Unsat(
      multipliers=Array::make(self.constraints.length(), frac_zero()),
    )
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
      out[name] = self.val[i].real.add(self.val[i].delta.mul(eps))
    }
  }
  for c in self.constraints {
    let mut lhs = frac_zero()
    for pair in c.terms {
      lhs = lhs.add(out.get(pair.0).unwrap_or(frac_zero()).mul(pair.1))
    }
    if (c.strict && lhs >= c.rhs) || (!c.strict && lhs > c.rhs) {
      return Unsat(
        multipliers=Array::make(self.constraints.length(), frac_zero()),
      )
    }
  }
  Sat(out)
}
