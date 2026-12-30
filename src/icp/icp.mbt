///|
/// Exact rational closed interval `[lo, hi]` with outward-rounded operations.
#derive(Eq)
pub(all) struct Interval {
  lo : @moonnum.Fraction
  hi : @moonnum.Fraction
}

///|
/// Return `true` when the interval is empty (`lo > hi`).
pub fn Interval::is_empty(self : Interval) -> Bool {
  self.lo > self.hi
}

///|
/// Intersect two intervals.
pub fn Interval::intersect(self : Interval, other : Interval) -> Interval {
  let lo = if self.lo > other.lo { self.lo } else { other.lo }
  let hi = if self.hi < other.hi { self.hi } else { other.hi }
  { lo, hi, }
}

///|
/// Interval addition `[a.lo + b.lo, a.hi + b.hi]`.
pub fn Interval::add(self : Interval, other : Interval) -> Interval {
  { lo: self.lo.add(other.lo), hi: self.hi.add(other.hi), }
}

///|
/// Interval subtraction `[a.lo - b.hi, a.hi - b.lo]`.
pub fn Interval::sub(self : Interval, other : Interval) -> Interval {
  { lo: self.lo.sub(other.hi), hi: self.hi.sub(other.lo), }
}

///|
/// Interval multiplication over all four endpoint products.
pub fn Interval::mul(self : Interval, other : Interval) -> Interval {
  let p1 = self.lo.mul(other.lo)
  let p2 = self.lo.mul(other.hi)
  let p3 = self.hi.mul(other.lo)
  let p4 = self.hi.mul(other.hi)
  let mut lo = p1
  let mut hi = p1
  for p in [p2, p3, p4] {
    if p < lo {
      lo = p
    }
    if p > hi {
      hi = p
    }
  }
  { lo, hi, }
}

///|
/// Variable domain box tracking the premise constraint IDs that justified each tightening.
struct ReasonedBox {
  bounds : Map[String, Interval]
  reasons : Map[String, Array[Int32]]
}

///|
/// Create an empty reasoned interval box.
pub fn ReasonedBox::new() -> ReasonedBox {
  { bounds: Map([]), reasons: Map([]), }
}

///|
/// Set or tighten variable `name`'s interval justified by premise literal `premise`.
pub fn ReasonedBox::tighten(
  self : ReasonedBox,
  name : String,
  iv : Interval,
  premise : Int32,
) -> Bool {
  let next = match self.bounds.get(name) {
    Some(cur) => cur.intersect(iv)
    None => iv
  }
  self.bounds[name] = next
  let rs = match self.reasons.get(name) {
    Some(xs) => xs
    None => {
      let xs : Array[Int32] = []
      self.reasons[name] = xs
      xs
    }
  }
  if !rs.contains(premise) {
    rs.push(premise)
  }
  !next.is_empty()
}

///|
/// Retrieve the current interval for variable `name`.
pub fn ReasonedBox::get(self : ReasonedBox, name : String) -> Interval? {
  self.bounds.get(name)
}

///|
/// Retrieve the premise IDs justifying the bounds on `name`.
pub fn ReasonedBox::premises_for(
  self : ReasonedBox,
  name : String,
) -> Array[Int32] {
  self.reasons.get(name).unwrap_or([]).copy()
}

///|
/// Polynomial expression AST for interval constraint propagation.
pub(all) enum PolyExpr {
  Const(@moonnum.Fraction)
  Var(String)
  Add(PolyExpr, PolyExpr)
  Sub(PolyExpr, PolyExpr)
  Mul(PolyExpr, PolyExpr)
}

///|
/// Nonlinear inequality constraint `lhs <= rhs` tagged with a premise ID.
pub(all) struct PolyConstraint {
  id : Int32
  lhs : PolyExpr
  rhs : @moonnum.Fraction
}

///|
/// Result of running HC4-Revise interval contraction.
pub(all) enum IcpResult {
  Contracted
  Conflict(Array[Int32])
}

///|
fn eval_iv(expr : PolyExpr, box : ReasonedBox) -> Interval? {
  match expr {
    Const(c) => Some({ lo: c, hi: c, })
    Var(name) => box.get(name)
    Add(a, b) =>
      match (eval_iv(a, box), eval_iv(b, box)) {
        (Some(ia), Some(ib)) => Some(ia.add(ib))
        _ => None
      }
    Sub(a, b) =>
      match (eval_iv(a, box), eval_iv(b, box)) {
        (Some(ia), Some(ib)) => Some(ia.sub(ib))
        _ => None
      }
    Mul(a, b) =>
      match (eval_iv(a, box), eval_iv(b, box)) {
        (Some(ia), Some(ib)) => Some(ia.mul(ib))
        _ => None
      }
  }
}

///|
fn collect_expr_vars(expr : PolyExpr, out : Array[String]) -> Unit {
  match expr {
    Const(_) => ()
    Var(name) => if !out.contains(name) { out.push(name) }
    Add(a, b) | Sub(a, b) | Mul(a, b) => {
      collect_expr_vars(a, out)
      collect_expr_vars(b, out)
    }
  }
}

///|
/// Interval constraint propagation solver using HC4-style contraction with premise explanations.
struct IcpSolver {
  constraints : Array[PolyConstraint]
}

///|
/// Create an empty `IcpSolver`.
pub fn IcpSolver::new() -> IcpSolver {
  { constraints: [], }
}

///|
/// Register a polynomial inequality constraint `lhs <= rhs` with premise ID `id`.
pub fn IcpSolver::add_constraint(
  self : IcpSolver,
  id : Int32,
  lhs : PolyExpr,
  rhs : @moonnum.Fraction,
) -> Unit {
  self.constraints.push({ id, lhs, rhs, })
}

///|
fn revise_le(
  expr : PolyExpr,
  target_hi : @moonnum.Fraction,
  box : ReasonedBox,
  premise : Int32,
) -> Bool {
  let zero = @moonnum.Fraction::of_int(@bigint.BigInt::from_int(0))
  match expr {
    Const(c) => c <= target_hi
    Var(name) =>
      match box.get(name) {
        Some(cur) => {
          let next_hi = if target_hi < cur.hi { target_hi } else { cur.hi }
          box.tighten(name, { lo: cur.lo, hi: next_hi, }, premise)
        }
        None => true
      }
    Add(a, b) =>
      match (eval_iv(a, box), eval_iv(b, box)) {
        (Some(ia), Some(ib)) =>
          revise_le(a, target_hi.sub(ib.lo), box, premise) &&
          revise_le(b, target_hi.sub(ia.lo), box, premise)
        _ => true
      }
    Sub(a, b) =>
      match (eval_iv(a, box), eval_iv(b, box)) {
        (Some(ia), Some(ib)) =>
          revise_le(a, target_hi.add(ib.hi), box, premise) &&
          revise_ge(b, ia.lo.sub(target_hi), box, premise)
        _ => true
      }
    Mul(Var(n1), Var(n2)) if n1 == n2 => target_hi >= zero
    Mul(a, b) =>
      match (eval_iv(a, box), eval_iv(b, box)) {
        (Some(ia), Some(ib)) => {
          let ok_a = if ib.lo > zero {
            let q = target_hi.divide(ib.lo) catch { _ => return true }
            revise_le(a, q, box, premise)
          } else if ib.hi < zero {
            let q = target_hi.divide(ib.hi) catch { _ => return true }
            revise_ge(a, q, box, premise)
          } else {
            true
          }
          if !ok_a {
            return false
          }
          if ia.lo > zero {
            let q = target_hi.divide(ia.lo) catch { _ => return true }
            revise_le(b, q, box, premise)
          } else if ia.hi < zero {
            let q = target_hi.divide(ia.hi) catch { _ => return true }
            revise_ge(b, q, box, premise)
          } else {
            true
          }
        }
        _ => true
      }
  }
}

///|
fn revise_ge(
  expr : PolyExpr,
  target_lo : @moonnum.Fraction,
  box : ReasonedBox,
  premise : Int32,
) -> Bool {
  let zero = @moonnum.Fraction::of_int(@bigint.BigInt::from_int(0))
  match expr {
    Const(c) => c >= target_lo
    Var(name) =>
      match box.get(name) {
        Some(cur) => {
          let next_lo = if target_lo > cur.lo { target_lo } else { cur.lo }
          box.tighten(name, { lo: next_lo, hi: cur.hi, }, premise)
        }
        None => true
      }
    Add(a, b) =>
      match (eval_iv(a, box), eval_iv(b, box)) {
        (Some(ia), Some(ib)) =>
          revise_ge(a, target_lo.sub(ib.hi), box, premise) &&
          revise_ge(b, target_lo.sub(ia.hi), box, premise)
        _ => true
      }
    Sub(a, b) =>
      match (eval_iv(a, box), eval_iv(b, box)) {
        (Some(ia), Some(ib)) =>
          revise_ge(a, target_lo.add(ib.lo), box, premise) &&
          revise_le(b, ia.hi.sub(target_lo), box, premise)
        _ => true
      }
    Mul(a, b) =>
      match (eval_iv(a, box), eval_iv(b, box)) {
        (Some(ia), Some(ib)) => {
          let ok_a = if ib.lo > zero {
            let q = target_lo.divide(ib.lo) catch { _ => return true }
            revise_ge(a, q, box, premise)
          } else if ib.hi < zero {
            let q = target_lo.divide(ib.hi) catch { _ => return true }
            revise_le(a, q, box, premise)
          } else {
            true
          }
          if !ok_a {
            return false
          }
          if ia.lo > zero {
            let q = target_lo.divide(ia.lo) catch { _ => return true }
            revise_ge(b, q, box, premise)
          } else if ia.hi < zero {
            let q = target_lo.divide(ia.hi) catch { _ => return true }
            revise_le(b, q, box, premise)
          } else {
            true
          }
        }
        _ => true
      }
  }
}

///|
/// Propagate all constraints over `box`, returning `Conflict(premises)` when an empty box is proven.
pub fn IcpSolver::propagate(
  self : IcpSolver,
  box : ReasonedBox,
  max_rounds~ : Int32 = 8,
) -> IcpResult {
  for _r = 0; _r < max_rounds; _r = _r + 1 {
    for c in self.constraints {
      if eval_iv(c.lhs, box) is Some(iv) {
        if iv.lo > c.rhs {
          let premises : Array[Int32] = [c.id]
          let vars : Array[String] = []
          collect_expr_vars(c.lhs, vars)
          for v in vars {
            for p in box.premises_for(v) {
              if !premises.contains(p) {
                premises.push(p)
              }
            }
          }
          return Conflict(premises)
        }
        if !revise_le(c.lhs, c.rhs, box, c.id) {
          let premises = [c.id]
          let vars : Array[String] = []
          collect_expr_vars(c.lhs, vars)
          for v in vars {
            for p in box.premises_for(v) {
              if !premises.contains(p) {
                premises.push(p)
              }
            }
          }
          return Conflict(premises)
        }
      }
    }
  }
  Contracted
}
