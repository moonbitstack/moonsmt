///|
/// Nelson-Oppen `TheorySolver` implementation exposing `EufSolver` to `@smtlib.CombinationBus`.
pub impl @ir.TheorySolver for EufSolver with fn name(_self) {
  "euf"
}

///|
pub impl @ir.TheorySolver for EufSolver with fn push(self) {
  self.push()
}

///|
pub impl @ir.TheorySolver for EufSolver with fn pop(self, levels) {
  self.pop(levels~)
}

///|
pub impl @ir.TheorySolver for EufSolver with fn assert_eq(self, a, b) {
  self.assert_eq(a, b)
}

///|
pub impl @ir.TheorySolver for EufSolver with fn assert_neq(self, a, b) {
  self.assert_neq(a, b)
}

///|
pub impl @ir.TheorySolver for EufSolver with fn check(self) {
  self.check()
}

///|
pub impl @ir.TheorySolver for EufSolver with fn deduced_equalities(self) {
  let out : Array[(@ir.TermId, @ir.TermId)] = []
  let reps : Map[Int32, @ir.TermId] = Map([])
  for app in self.uf_apps {
    let tid = app.0
    let r = self.rep(tid)
    match reps.get(r) {
      Some(prev) => if prev != tid { out.push((prev, tid)) }
      None => reps[r] = tid
    }
  }
  out
}

///|
/// Instantiate multi-trigger conjunctive patterns against registered UF applications.
pub fn EufSolver::ematch_multi(
  self : EufSolver,
  triggers : Array[Trigger],
) -> Array[Map[String, @ir.TermId]] {
  if triggers.length() == 0 {
    return []
  }
  let mut bindings = self.ematch_instances(triggers[0])
  for i = 1; i < triggers.length(); i = i + 1 {
    let next_matches = self.ematch_instances(triggers[i])
    let merged : Array[Map[String, @ir.TermId]] = []
    for b1 in bindings {
      for b2 in next_matches {
        let m : Map[String, @ir.TermId] = Map([])
        let mut ok = true
        for k, v in b1 {
          m[k] = v
        }
        for k, v in b2 {
          match m.get(k) {
            Some(prev) => if prev != v { ok = false }
            None => m[k] = v
          }
        }
        if ok {
          merged.push(m)
        }
      }
    }
    bindings = merged
  }
  bindings
}
