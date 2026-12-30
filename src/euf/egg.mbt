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
fn EufSolver::build_egglog(
  self : EufSolver,
) -> (@stlegraph.Egglog, Map[Int32, @stlegraph.EClassId]) {
  let eg = @stlegraph.Egglog::new()
  let ids : Map[Int32, @stlegraph.EClassId] = Map([])
  fn intern(tid : Int32) -> @stlegraph.EClassId {
    match ids.get(tid) {
      Some(id) => id
      None => {
        let id = eg.fresh()
        ids[tid] = id
        id
      }
    }
  }
  let defined : Map[String, Bool] = Map([])
  for app in self.uf_apps {
    let (tid, fname, args) = app
    if !defined.contains(fname) {
      eg.define_function(fname, args.length())
      defined[fname] = true
    }
    let val_args : Array[@stlegraph.Value] = args.map(a => {
      @stlegraph.Value::Id(intern(a))
    })
    let res = eg.app(fname, val_args[:])
    let _ = eg.union(intern(tid), res, reason="uf_def")
  }
  for pair in self.eq_log {
    let _ = eg.union(intern(pair.0), intern(pair.1), reason="assert_eq")
  }
  let _ = eg.rebuild()
  (eg, ids)
}

///|
/// Build a `@moonstl/egraph.Egglog` relational congruence closure mirroring this
/// solver's registered UF applications and asserted equalities.
pub fn EufSolver::to_egglog(self : EufSolver) -> @stlegraph.Egglog {
  self.build_egglog().0
}

///|
/// Check whether two terms are congruent via `@moonstl/egraph.Egglog` saturation.
pub fn EufSolver::egglog_equiv(
  self : EufSolver,
  a : @ir.TermId,
  b : @ir.TermId,
) -> Bool {
  if a == b {
    return true
  }
  let (eg, ids) = self.build_egglog()
  match (ids.get(a), ids.get(b)) {
    (Some(ia), Some(ib)) => eg.equiv(ia, ib)
    _ => false
  }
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
