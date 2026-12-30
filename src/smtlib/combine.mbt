///|
/// Nelson-Oppen / Delayed Theory Combination (DTC) bus coordinating interface
/// equality propagation across registered `@ir.TheorySolver` instances.
struct CombinationBus {
  theories : Array[&@ir.TheorySolver]
  shared_eqs : Array[(@ir.TermId, @ir.TermId)]
  scope_marks : Array[Int32]
  mut conflict_source : String?
}

///|
/// Create an empty multi-theory combination bus.
pub fn CombinationBus::new() -> CombinationBus {
  { theories: [], shared_eqs: [], scope_marks: [], conflict_source: None, }
}

///|
/// Return the name of the theory solver that reported the last conflict, if any.
pub fn CombinationBus::conflict_theory(self : CombinationBus) -> String? {
  self.conflict_source
}

///|
/// Register a theory solver on the shared-equality bus.
pub fn CombinationBus::register(
  self : CombinationBus,
  theory : &@ir.TheorySolver,
) -> Unit {
  self.theories.push(theory)
}

///|
/// Save scope state across all registered theory solvers.
pub fn CombinationBus::push(self : CombinationBus) -> Unit {
  self.scope_marks.push(self.shared_eqs.length())
  for t in self.theories {
    t.push()
  }
}

///|
/// Restore `levels` scopes across all registered theory solvers.
pub fn CombinationBus::pop(self : CombinationBus, levels~ : Int32 = 1) -> Unit {
  for _i = 0; _i < levels; _i = _i + 1 {
    guard self.scope_marks.pop() is Some(mark) else { break }
    while self.shared_eqs.length() > mark {
      let _ = self.shared_eqs.pop()
    }
  }
  for t in self.theories {
    t.pop(levels)
  }
}

///|
/// Broadcast a shared interface equality to all registered theory solvers.
pub fn CombinationBus::broadcast_eq(
  self : CombinationBus,
  a : @ir.TermId,
  b : @ir.TermId,
) -> Unit {
  if a == b {
    return
  }
  self.shared_eqs.push((a, b))
  for t in self.theories {
    t.assert_eq(a, b)
  }
}

///|
/// Broadcast a shared interface disequality to all registered theory solvers.
pub fn CombinationBus::broadcast_neq(
  self : CombinationBus,
  a : @ir.TermId,
  b : @ir.TermId,
) -> Unit {
  for t in self.theories {
    t.assert_neq(a, b)
  }
}

///|
/// Run Nelson-Oppen fixpoint propagation across all registered theories.
/// Returns `false` if any theory detects a conflict.
pub fn CombinationBus::check(
  self : CombinationBus,
  max_rounds~ : Int32 = 32,
) -> Bool {
  self.conflict_source = None
  let seen : Map[String, Bool] = Map([])
  for pair in self.shared_eqs {
    seen["\{pair.0}:\{pair.1}"] = true
    seen["\{pair.1}:\{pair.0}"] = true
  }
  for _round = 0; _round < max_rounds; _round = _round + 1 {
    let mut propagated = false
    for t in self.theories {
      if !t.check() {
        self.conflict_source = Some(t.name())
        return false
      }
      for eq in t.deduced_equalities() {
        let k1 = "\{eq.0}:\{eq.1}"
        if eq.0 != eq.1 && !seen.contains(k1) {
          seen[k1] = true
          seen["\{eq.1}:\{eq.0}"] = true
          self.broadcast_eq(eq.0, eq.1)
          propagated = true
        }
      }
    }
    if !propagated {
      return true
    }
  }
  true
}
