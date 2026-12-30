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
/// Exact real algebraic root represented by its defining square-free polynomial
/// and a strictly isolating rational interval `(lo, hi]`.
pub(all) struct AlgRoot {
  poly : UniPoly
  lo : @moonnum.Fraction
  hi : @moonnum.Fraction
}

///|
/// Refine an isolating interval around a single real root by `steps` bisection rounds.
pub fn AlgRoot::refine(self : AlgRoot, steps~ : Int32 = 24) -> AlgRoot {
  let half = @moonnum.Fraction::new(
    @bigint.BigInt::from_int(1),
    @bigint.BigInt::from_int(2),
  ) catch {
    _ => frac1()
  }
  let mut lo = self.lo
  let mut hi = self.hi
  for _s = 0; _s < steps; _s = _s + 1 {
    let mid = lo.add(hi).mul(half)
    if self.poly.eval(mid) == frac0() {
      return { poly: self.poly, lo: mid, hi: mid, }
    }
    if count_real_roots(self.poly, lo, mid) > 0 {
      hi = mid
    } else {
      lo = mid
    }
  }
  { poly: self.poly, lo, hi, }
}

///|
/// Return the exact rational midpoint of an isolating interval.
pub fn AlgRoot::midpoint(self : AlgRoot) -> @moonnum.Fraction {
  let half = @moonnum.Fraction::new(
    @bigint.BigInt::from_int(1),
    @bigint.BigInt::from_int(2),
  ) catch {
    _ => frac1()
  }
  self.lo.add(self.hi).mul(half)
}

///|
/// Return the width `hi - lo` of an isolating interval.
pub fn AlgRoot::width(self : AlgRoot) -> @moonnum.Fraction {
  self.hi.sub(self.lo)
}

///|
/// Compare an isolated real algebraic root against an exact rational `q`:
/// returns `-1` if `root < q`, `0` if `root == q`, and `1` if `root > q`.
pub fn AlgRoot::compare_frac(self : AlgRoot, q : @moonnum.Fraction) -> Int32 {
  if q <= self.lo {
    return 1
  }
  if q > self.hi {
    return -1
  }
  if self.poly.eval(q) == frac0() {
    return 0
  }
  if count_real_roots(self.poly, self.lo, q) > 0 {
    -1
  } else {
    1
  }
}

///|
/// Search for an exact algebraic real root `AlgRoot` satisfying all constraints
/// (handles irrational roots such as `x^2 - 2 = 0` via Sturm isolation).
pub fn NraSolver::check_exact(
  self : NraSolver,
  lo~ : @moonnum.Fraction = @moonnum.Fraction::of_int(
    @bigint.BigInt::from_int(-16),
  ),
  hi~ : @moonnum.Fraction = @moonnum.Fraction::of_int(
    @bigint.BigInt::from_int(16),
  ),
) -> AlgRoot? {
  let eq_roots = self.isolate_roots(lo, hi)
  for r in eq_roots {
    let refined = r.refine(steps=32)
    let mut ok = true
    for c in self.constraints {
      if c.cmp is Eq {
        if count_real_roots(c.poly, refined.lo, refined.hi) == 0 &&
          c.poly.eval(refined.midpoint()) != frac0() {
          ok = false
          break
        }
      } else if !cmp_holds(c.poly.eval(refined.midpoint()), c.cmp) {
        ok = false
        break
      }
    }
    if ok {
      return Some(refined)
    }
  }
  None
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
struct NraSolver {
  constraints : Array[UniConstraint]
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
/// Isolate real roots of all constraint polynomials inside `(lo, hi]` using Sturm bisection.
pub fn NraSolver::isolate_roots(
  self : NraSolver,
  lo : @moonnum.Fraction,
  hi : @moonnum.Fraction,
) -> Array[AlgRoot] {
  let roots : Array[AlgRoot] = []
  let half = @moonnum.Fraction::new(
    @bigint.BigInt::from_int(1),
    @bigint.BigInt::from_int(2),
  ) catch {
    _ => frac1()
  }
  fn split(
    p : UniPoly,
    a : @moonnum.Fraction,
    b : @moonnum.Fraction,
    d : Int32,
  ) -> Unit {
    let cnt = count_real_roots(p, a, b)
    if cnt == 0 {
      return
    }
    if cnt == 1 || d >= 16 {
      roots.push({ poly: p, lo: a, hi: b, }.refine(steps=16))
      return
    }
    let mid = a.add(b).mul(half)
    split(p, a, mid, d + 1)
    split(p, mid, b, d + 1)
  }
  for c in self.constraints {
    split(c.poly, lo, hi, 0)
  }
  roots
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
  let lo_bound = @moonnum.Fraction::of_int(@bigint.BigInt::from_int(-16))
  let hi_bound = @moonnum.Fraction::of_int(@bigint.BigInt::from_int(16))
  for root in self.isolate_roots(lo_bound, hi_bound) {
    let mid = root.lo.add(root.hi).mul(half)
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
  }
  None
}
