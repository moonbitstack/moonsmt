///|
/// Backtrackable proof-forest edge recording why two terms were merged.
priv struct ProofEdge {
  to : Int32
  a : Int32
  b : Int32
}

///|
/// Backtrackable scope frame for `EufSolver::push`/`pop`.
priv struct EufFrame {
  eq_len : Int32
  neq_len : Int32
  uf_len : Int32
}

///|
/// Quantifier pattern trigger for E-matching ground instantiation.
pub(all) struct Trigger {
  fn_name : String
  var_args : Array[String]
}

///|
/// Congruence closure engine for quantifier-free uninterpreted functions (`QF_UF`).
/// Includes backtrackable `push`/`pop`, a proof forest for minimal equality explanations,
/// and basic E-matching trigger instantiation.
pub struct EufSolver {
  priv mut dsu : @stltree.DisjointSet
  priv uf_apps : Array[(Int32, String, Array[Int32])]
  priv eq_log : Array[(Int32, Int32)]
  priv disequalities : Array[(Int32, Int32)]
  priv forest : Map[Int32, Array[ProofEdge]]
  priv frames : Array[EufFrame]
  priv mut conflict : String?
  priv mut conflict_pair : (Int32, Int32)?
}

///|
/// Create an empty congruence-closure engine.
pub fn EufSolver::new() -> EufSolver {
  {
    dsu: @stltree.DisjointSet::new(),
    uf_apps: [],
    eq_log: [],
    disequalities: [],
    forest: Map([]),
    frames: [],
    conflict: None,
    conflict_pair: None,
  }
}

///|
fn EufSolver::ensure(self : EufSolver, n : Int32) -> Unit {
  while self.dsu.length() <= n {
    let _ = self.dsu.add()
  }
}

///|
fn EufSolver::add_forest_edge(self : EufSolver, a : Int32, b : Int32) -> Unit {
  if a == b {
    return
  }
  let ea = match self.forest.get(a) {
    Some(xs) => xs
    None => {
      let xs : Array[ProofEdge] = []
      self.forest[a] = xs
      xs
    }
  }
  ea.push({ to: b, a, b, })
  let eb = match self.forest.get(b) {
    Some(xs) => xs
    None => {
      let xs : Array[ProofEdge] = []
      self.forest[b] = xs
      xs
    }
  }
  eb.push({ to: a, a, b, })
}

///|
fn EufSolver::rebuild_dsu(self : EufSolver) -> Unit {
  let max_len = self.dsu.length()
  let fresh = @stltree.DisjointSet::new()
  while fresh.length() < max_len {
    let _ = fresh.add()
  }
  self.forest.clear()
  for pair in self.eq_log {
    let (a, b) = pair
    if !fresh.connected(a, b) {
      let _ = fresh.union(a, b)
      self.add_forest_edge(a, b)
    }
  }
  self.dsu = fresh
  self.conflict = None
  self.conflict_pair = None
}

///|
/// Save the current equality, disequality, and term state for backtracking.
pub fn EufSolver::push(self : EufSolver) -> Unit {
  self.frames.push({
    eq_len: self.eq_log.length(),
    neq_len: self.disequalities.length(),
    uf_len: self.uf_apps.length(),
  })
}

///|
/// Restore `levels` scopes back by truncating logs and rebuilding the proof forest.
pub fn EufSolver::pop(self : EufSolver, levels~ : Int32 = 1) -> Unit {
  let mut restored = false
  for _i = 0; _i < levels; _i = _i + 1 {
    guard self.frames.pop() is Some(f) else { break }
    while self.eq_log.length() > f.eq_len {
      let _ = self.eq_log.pop()
    }
    while self.disequalities.length() > f.neq_len {
      let _ = self.disequalities.pop()
    }
    while self.uf_apps.length() > f.uf_len {
      let _ = self.uf_apps.pop()
    }
    restored = true
  }
  if restored {
    self.rebuild_dsu()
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
  self.eq_log.push((a, b))
  if !self.dsu.connected(a, b) {
    let _ = self.dsu.union(a, b)
    self.add_forest_edge(a, b)
  }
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
  self.conflict_pair = None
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
              self.add_forest_edge(id1, id2)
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
      self.conflict_pair = Some(pair)
      return false
    }
  }
  true
}

///|
/// Return the shortest equality explanation path between `a` and `b` in the proof forest.
pub fn EufSolver::explain_eq(
  self : EufSolver,
  a : @ir.TermId,
  b : @ir.TermId,
) -> Array[(Int32, Int32)] {
  if a == b {
    return []
  }
  let visited : Map[Int32, Bool] = Map([])
  let parent : Map[Int32, (Int32, Int32, Int32)] = Map([])
  let queue : Array[Int32] = [a]
  visited[a] = true
  let mut head = 0
  let mut found = false
  while head < queue.length() {
    let cur = queue[head]
    head = head + 1
    if cur == b {
      found = true
      break
    }
    if self.forest.get(cur) is Some(edges) {
      for e in edges {
        if !visited.contains(e.to) {
          visited[e.to] = true
          parent[e.to] = (cur, e.a, e.b)
          queue.push(e.to)
        }
      }
    }
  }
  if !found {
    return []
  }
  let path : Array[(Int32, Int32)] = []
  let mut node = b
  while node != a {
    guard parent.get(node) is Some((prev, ea, eb)) else { break }
    path.push((ea, eb))
    node = prev
  }
  path.rev_in_place()
  path
}

///|
/// Return the minimal equality chain explaining the most recent conflict, or `[]`.
pub fn EufSolver::minimal_conflict(self : EufSolver) -> Array[(Int32, Int32)] {
  match self.conflict_pair {
    Some((a, b)) => self.explain_eq(a, b)
    None => []
  }
}

///|
/// Instantiate ground variable bindings matching `trigger` against registered UF terms.
pub fn EufSolver::ematch_instances(
  self : EufSolver,
  trigger : Trigger,
) -> Array[Map[String, @ir.TermId]] {
  let out : Array[Map[String, @ir.TermId]] = []
  for app in self.uf_apps {
    let (_tid, fname, args) = app
    if fname == trigger.fn_name && args.length() == trigger.var_args.length() {
      let binding : Map[String, @ir.TermId] = Map([])
      let mut ok = true
      for i = 0; i < args.length(); i = i + 1 {
        let vname = trigger.var_args[i]
        let rep = self.rep(args[i])
        match binding.get(vname) {
          Some(prev) => if prev != rep { ok = false }
          None => binding[vname] = rep
        }
      }
      if ok {
        out.push(binding)
      }
    }
  }
  out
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
