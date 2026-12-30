///|
/// Three-valued known-bits abstract domain for a bit-vector of width `width`.
/// Bit `i` is known-0 when `zeros` has bit `i` set, known-1 when `ones` has bit `i` set.
#derive(Eq)
pub(all) struct KnownBits {
  width : Int32
  zeros : UInt64
  ones : UInt64
}

///|
/// Unconstrained known-bits domain of the given bit width.
pub fn KnownBits::top(width : Int32) -> KnownBits {
  { width, zeros: 0UL, ones: 0UL, }
}

///|
/// Exact constant known-bits domain.
pub fn KnownBits::constant(width : Int32, val : UInt64) -> KnownBits {
  let m = bv_width_mask(width)
  let v = val & m
  { width, zeros: (v ^ m) & m, ones: v, }
}

///|
/// Return `true` when known-0 and known-1 masks conflict on any bit.
pub fn KnownBits::is_conflict(self : KnownBits) -> Bool {
  (self.zeros & self.ones) != 0UL
}

///|
/// Return the minimum unsigned value consistent with these known bits.
pub fn KnownBits::umin(self : KnownBits) -> UInt64 {
  self.ones & bv_width_mask(self.width)
}

///|
/// Return the maximum unsigned value consistent with these known bits.
pub fn KnownBits::umax(self : KnownBits) -> UInt64 {
  let m = bv_width_mask(self.width)
  (self.zeros ^ m) & m
}

///|
/// Intersect (meet) two known-bits domains.
pub fn KnownBits::meet(self : KnownBits, other : KnownBits) -> KnownBits {
  {
    width: self.width,
    zeros: self.zeros | other.zeros,
    ones: self.ones | other.ones,
  }
}

///|
/// Abstract bitwise AND on known-bits domains.
pub fn KnownBits::bit_and(self : KnownBits, other : KnownBits) -> KnownBits {
  {
    width: self.width,
    zeros: self.zeros | other.zeros,
    ones: self.ones & other.ones,
  }
}

///|
/// Abstract bitwise OR on known-bits domains.
pub fn KnownBits::bit_or(self : KnownBits, other : KnownBits) -> KnownBits {
  {
    width: self.width,
    zeros: self.zeros & other.zeros,
    ones: self.ones | other.ones,
  }
}

///|
/// Abstract bitwise XOR on known-bits domains.
pub fn KnownBits::bit_xor(self : KnownBits, other : KnownBits) -> KnownBits {
  {
    width: self.width,
    zeros: (self.zeros & other.zeros) | (self.ones & other.ones),
    ones: (self.zeros & other.ones) | (self.ones & other.zeros),
  }
}

///|
/// Abstract bitwise NOT on a known-bits domain.
pub fn KnownBits::bit_not(self : KnownBits) -> KnownBits {
  { width: self.width, zeros: self.ones, ones: self.zeros, }
}

///|
/// Word-level known-bits domain propagator implementing `@ir.TheoryPropagator`
/// to prune contradictory bit-vector literal assignments before bit-blasting.
struct BvDomainPropagator {
  bindings : Map[Int32, (String, KnownBits)]
  active : Array[Int32]
  marks : Array[Int32]
}

///|
/// Create an empty word-level bit-vector domain propagator.
pub fn BvDomainPropagator::new() -> BvDomainPropagator {
  { bindings: Map([]), active: [], marks: [], }
}

///|
/// Bind DIMACS literal `lit` to a known-bits constraint on variable `name`.
pub fn BvDomainPropagator::bind_known(
  self : BvDomainPropagator,
  lit : Int32,
  name : String,
  kb : KnownBits,
) -> Unit {
  self.bindings[lit] = (name, kb)
}

///|
pub impl @ir.TheoryPropagator for BvDomainPropagator with fn name(_self) {
  "bv_domain"
}

///|
pub impl @ir.TheoryPropagator for BvDomainPropagator with fn push(self) {
  self.marks.push(self.active.length())
}

///|
pub impl @ir.TheoryPropagator for BvDomainPropagator with fn pop(self, count) {
  for _i = 0; _i < count; _i = _i + 1 {
    guard self.marks.pop() is Some(m) else { break }
    while self.active.length() > m {
      let _ = self.active.pop()
    }
  }
}

///|
pub impl @ir.TheoryPropagator for BvDomainPropagator with fn on_assign(
  self,
  lit,
) {
  if !self.bindings.contains(lit) {
    return []
  }
  self.active.push(lit)
  let (name, kb) = self.bindings.get(lit).unwrap()
  let mut cur = kb
  for other in self.active {
    if other == lit {
      continue
    }
    if self.bindings.get(other) is Some((oname, okb)) && oname == name {
      cur = cur.meet(okb)
      if cur.is_conflict() {
        return [[-lit, -other]]
      }
    }
  }
  []
}

///|
pub impl @ir.TheoryPropagator for BvDomainPropagator with fn check_final(self) {
  let domains : Map[String, (KnownBits, Array[Int32])] = Map([])
  for lit in self.active {
    if self.bindings.get(lit) is Some((name, kb)) {
      match domains.get(name) {
        Some((cur, lits)) => {
          let next = cur.meet(kb)
          lits.push(lit)
          if next.is_conflict() {
            return Some([lits.map(l => -l)])
          }
          domains[name] = (next, lits)
        }
        None => domains[name] = (kb, [lit])
      }
    }
  }
  None
}
