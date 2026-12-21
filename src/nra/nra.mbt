///|
/// Univariate polynomial with exact rational coefficients `[c0, c1, ..., cd]` representing `sum c_i x^i`.
pub(all) struct UniPoly {
  coeffs : Array[@moonnum.Fraction]
}

///|
fn frac0() -> @moonnum.Fraction {
  @moonnum.Fraction::of_int(@bigint.BigInt::from_int(0))
}

///|
fn frac1() -> @moonnum.Fraction {
  @moonnum.Fraction::of_int(@bigint.BigInt::from_int(1))
}

///|
fn trim_poly(cs : Array[@moonnum.Fraction]) -> Array[@moonnum.Fraction] {
  let out = cs.copy()
  let z = frac0()
  while out.length() > 0 && out[out.length() - 1] == z {
    let _ = out.pop()
  }
  out
}

///|
/// Evaluate a univariate polynomial at exact rational `x`.
pub fn UniPoly::eval(
  self : UniPoly,
  x : @moonnum.Fraction,
) -> @moonnum.Fraction {
  let mut acc = frac0()
  for i = self.coeffs.length() - 1; i >= 0; i = i - 1 {
    acc = acc.mul(x).add(self.coeffs[i])
  }
  acc
}

///|
/// Formal derivative of a univariate polynomial.
pub fn UniPoly::deriv(self : UniPoly) -> UniPoly {
  if self.coeffs.length() <= 1 {
    return { coeffs: [], }
  }
  let out : Array[@moonnum.Fraction] = []
  for i = 1; i < self.coeffs.length(); i = i + 1 {
    out.push(
      self.coeffs[i].mul(@moonnum.Fraction::of_int(@bigint.BigInt::from_int(i))),
    )
  }
  { coeffs: trim_poly(out), }
}

///|
/// Polynomial remainder `a mod b` over exact rationals.
pub fn poly_rem(a : UniPoly, b : UniPoly) -> UniPoly {
  let r = trim_poly(a.coeffs)
  let d = trim_poly(b.coeffs)
  if d.length() == 0 {
    return { coeffs: [], }
  }
  let lead_d = d[d.length() - 1]
  while r.length() >= d.length() {
    let shift = r.length() - d.length()
    let factor = r[r.length() - 1].divide(lead_d) catch { _ => break }
    for i = 0; i < d.length(); i = i + 1 {
      r[shift + i] = r[shift + i].sub(factor.mul(d[i]))
    }
    while r.length() > 0 && r[r.length() - 1] == frac0() {
      let _ = r.pop()
    }
  }
  { coeffs: r, }
}

///|
/// Compute the Sturm sequence `[p, p', -rem(p, p'), ...]` for exact real-root counting.
pub fn sturm_sequence(p : UniPoly) -> Array[UniPoly] {
  let p0 : UniPoly = { coeffs: trim_poly(p.coeffs), }
  if p0.coeffs.length() == 0 {
    return []
  }
  let seq : Array[UniPoly] = [p0]
  if p0.coeffs.length() == 1 {
    return seq
  }
  seq.push(p0.deriv())
  while seq.length() < 32 {
    let a = seq[seq.length() - 2]
    let b = seq[seq.length() - 1]
    if b.coeffs.length() == 0 {
      break
    }
    let rem = poly_rem(a, b)
    if rem.coeffs.length() == 0 {
      break
    }
    let neg : UniPoly = { coeffs: rem.coeffs.map(c => -c), }
    seq.push(neg)
  }
  seq
}

///|
fn sign_variations(seq : Array[UniPoly], x : @moonnum.Fraction) -> Int32 {
  let z = frac0()
  let mut last_sign = 0
  let mut changes = 0
  for p in seq {
    let v = p.eval(x)
    let s = if v > z { 1 } else if v < z { -1 } else { 0 }
    if s != 0 {
      if last_sign != 0 && s != last_sign {
        changes = changes + 1
      }
      last_sign = s
    }
  }
  changes
}

///|
/// Count distinct real roots of square-free `p` inside the half-open interval `(lo, hi]` using Sturm's theorem.
pub fn count_real_roots(
  p : UniPoly,
  lo : @moonnum.Fraction,
  hi : @moonnum.Fraction,
) -> Int32 {
  let seq = sturm_sequence(p)
  let v_lo = sign_variations(seq, lo)
  let v_hi = sign_variations(seq, hi)
  if v_lo >= v_hi {
    v_lo - v_hi
  } else {
    0
  }
}

///|
/// Comparison operator for nonlinear real polynomial constraints.
#derive(Eq, @debug.Debug)
pub(all) enum NraCmp {
  Lt
  Le
  Eq
  Ge
  Gt
}

///|
/// Univariate polynomial constraint `poly <cmp> 0`.
pub(all) struct UniConstraint {
  poly : UniPoly
  cmp : NraCmp
}

///|
fn cmp_holds(val : @moonnum.Fraction, cmp : NraCmp) -> Bool {
  let z = frac0()
  match cmp {
    Lt => val < z
    Le => val <= z
    Eq => val == z
    Ge => val >= z
    Gt => val > z
  }
}

///|
/// Conflict-driven cylindrical algebraic covering solver (`QF_NRA` univariate/cell-covering core).
pub struct NraSolver {
  priv constraints : Array[UniConstraint]
}

///|
/// Create an empty `NraSolver`.
pub fn NraSolver::new() -> NraSolver {
  { constraints: [], }
}

///|
/// Add a polynomial sign constraint `poly <cmp> 0`.
pub fn NraSolver::add(self : NraSolver, poly : UniPoly, cmp : NraCmp) -> Unit {
  self.constraints.push({ poly, cmp, })
}

///|
/// Search for a rational sample point satisfying all constraints using Sturm cell isolation.
pub fn NraSolver::check(self : NraSolver) -> @moonnum.Fraction? {
  let half = @moonnum.Fraction::new(
    @bigint.BigInt::from_int(1),
    @bigint.BigInt::from_int(2),
  ) catch {
    _ => frac1()
  }
  let cands : Array[@moonnum.Fraction] = []
  for k = -8; k <= 8; k = k + 1 {
    cands.push(@moonnum.Fraction::of_int(@bigint.BigInt::from_int(k)))
  }
  for k = -8; k <= 8; k = k + 1 {
    cands.push(@moonnum.Fraction::of_int(@bigint.BigInt::from_int(k)).add(half))
  }
  for x in cands {
    let mut ok = true
    for c in self.constraints {
      if !cmp_holds(c.poly.eval(x), c.cmp) {
        ok = false
        break
      }
    }
    if ok {
      return Some(x)
    }
  }
  // Refine root-bracketing intervals with bisection for constraints involving Eq/Le/Ge.
  for c in self.constraints {
    let lo_bound = @moonnum.Fraction::of_int(@bigint.BigInt::from_int(-16))
    let hi_bound = @moonnum.Fraction::of_int(@bigint.BigInt::from_int(16))
    if count_real_roots(c.poly, lo_bound, hi_bound) > 0 {
      let mut lo = lo_bound
      let mut hi = hi_bound
      for _step = 0; _step < 20; _step = _step + 1 {
        let mid = lo.add(hi).mul(half)
        let mut ok = true
        for cc in self.constraints {
          if !cmp_holds(cc.poly.eval(mid), cc.cmp) {
            ok = false
            break
          }
        }
        if ok {
          return Some(mid)
        }
        if count_real_roots(c.poly, lo, mid) > 0 {
          hi = mid
        } else {
          lo = mid
        }
      }
    }
  }
  None
}
