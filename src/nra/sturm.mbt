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
    seq.push({ coeffs: rem.coeffs.map(c => -c), })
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
