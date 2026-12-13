///|
/// Congruence closure engine for quantifier-free uninterpreted functions (`QF_UF`).
pub struct EufSolver {
  priv parent : Array[Int32]
  priv uf_apps : Array[(Int32, String, Array[Int32])]
  priv disequalities : Array[(Int32, Int32)]
  priv mut conflict : String?
}

///|
pub fn EufSolver::new() -> EufSolver {
  { parent: [], uf_apps: [], disequalities: [], conflict: None, }
}

///|
fn EufSolver::ensure(self : EufSolver, n : Int32) -> Unit {
  while self.parent.length() <= n {
    self.parent.push(self.parent.length())
  }
}

///|
fn EufSolver::find(self : EufSolver, x : Int32) -> Int32 {
  self.ensure(x)
  let mut cur = x
  while self.parent[cur] != cur {
    cur = self.parent[cur]
  }
  let root = cur
  let mut p = x
  while self.parent[p] != root {
    let nxt = self.parent[p]
    self.parent[p] = root
    p = nxt
  }
  root
}

///|
fn EufSolver::union(self : EufSolver, a : Int32, b : Int32) -> Bool {
  let ra = self.find(a)
  let rb = self.find(b)
  if ra == rb {
    return false
  }
  if ra < rb {
    self.parent[rb] = ra
  } else {
    self.parent[ra] = rb
  }
  true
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
pub fn EufSolver::assert_eq(
  self : EufSolver,
  a : @ir.TermId,
  b : @ir.TermId,
) -> Unit {
  let _ = self.union(a, b)
}

///|
pub fn EufSolver::assert_neq(
  self : EufSolver,
  a : @ir.TermId,
  b : @ir.TermId,
) -> Unit {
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
          self.find(id1) != self.find(id2) {
          let mut all_eq = true
          for k = 0; k < args1.length(); k = k + 1 {
            if self.find(args1[k]) != self.find(args2[k]) {
              all_eq = false
              break
            }
          }
          if all_eq {
            if self.union(id1, id2) {
              changed = true
            }
          }
        }
      }
    }
  }
  for pair in self.disequalities {
    if self.find(pair.0) == self.find(pair.1) {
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
  self.find(tid)
}

///|
pub fn EufSolver::conflict_reason(self : EufSolver) -> String? {
  self.conflict
}
