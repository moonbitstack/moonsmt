///|
/// Congruence closure engine for quantifier-free uninterpreted functions (`QF_UF`).
pub struct EufSolver {
  priv dsu : @stltree.DisjointSet
  priv uf_apps : Array[(Int32, String, Array[Int32])]
  priv disequalities : Array[(Int32, Int32)]
  priv mut conflict : String?
}

///|
/// Create an empty congruence-closure engine.
pub fn EufSolver::new() -> EufSolver {
  {
    dsu: @stltree.DisjointSet::new(),
    uf_apps: [],
    disequalities: [],
    conflict: None,
  }
}

///|
fn EufSolver::ensure(self : EufSolver, n : Int32) -> Unit {
  while self.dsu.length() <= n {
    let _ = self.dsu.add()
  }
}

///|
/// Register all UF application terms from the pool so congruence closure can propagate.
pub fn EufSolver::register_term(
  self : EufSolver,
  pool : @ir.TermPool,
  tid : @ir.TermId,
) -> Unit {
  self.ensure(tid)
  match pool.node(tid) {
    App(op=Uf(fname), args~, ..) => {
      for a in args {
        self.register_term(pool, a)
      }
      self.uf_apps.push((tid, fname, args))
    }
    App(args~, ..) =>
      for a in args {
        self.register_term(pool, a)
      }
    Ite(cond~, then_br~, else_br~, ..) => {
      self.register_term(pool, cond)
      self.register_term(pool, then_br)
      self.register_term(pool, else_br)
    }
    Distinct(args~) =>
      for a in args {
        self.register_term(pool, a)
      }
    _ => ()
  }
}

///|
/// Record equality between two pooled terms.
pub fn EufSolver::assert_eq(
  self : EufSolver,
  a : @ir.TermId,
  b : @ir.TermId,
) -> Unit {
  self.ensure(a)
  self.ensure(b)
  let _ = self.dsu.union(a, b)
}

///|
/// Record disequality between two pooled terms.
pub fn EufSolver::assert_neq(
  self : EufSolver,
  a : @ir.TermId,
  b : @ir.TermId,
) -> Unit {
  self.ensure(a)
  self.ensure(b)
  self.disequalities.push((a, b))
}

///|
/// Run congruence closure fixpoint and check all asserted disequalities.
pub fn EufSolver::check(self : EufSolver) -> Bool {
  self.conflict = None
  let mut changed = true
  while changed {
    changed = false
    for i = 0; i < self.uf_apps.length(); i = i + 1 {
      let (id1, fn1, args1) = self.uf_apps[i]
      for j = i + 1; j < self.uf_apps.length(); j = j + 1 {
        let (id2, fn2, args2) = self.uf_apps[j]
        if fn1 == fn2 &&
          args1.length() == args2.length() &&
          !self.dsu.connected(id1, id2) {
          let mut all_eq = true
          for k = 0; k < args1.length(); k = k + 1 {
            if !self.dsu.connected(args1[k], args2[k]) {
              all_eq = false
              break
            }
          }
          if all_eq {
            if self.dsu.union(id1, id2) {
              changed = true
            }
          }
        }
      }
    }
  }
  for pair in self.disequalities {
    if self.dsu.connected(pair.0, pair.1) {
      self.conflict = Some(
        "EUF congruence conflict on terms \{pair.0} and \{pair.1}",
      )
      return false
    }
  }
  true
}

///|
/// Return equivalence class representative id for a term (used to build Uninterpreted model values).
pub fn EufSolver::rep(self : EufSolver, tid : @ir.TermId) -> Int32 {
  self.ensure(tid)
  self.dsu.find(tid)
}

///|
/// Return the congruence conflict message from the last failed check.
pub fn EufSolver::conflict_reason(self : EufSolver) -> String? {
  self.conflict
}
