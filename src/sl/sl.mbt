///|
/// Spatial heap atom in inductive separation logic (`QF_SHID`).
#derive(Eq, @debug.Debug)
pub(all) enum HeapAtom {
  Emp
  PointsTo(loc~ : String, val~ : String)
  Lseg(src~ : String, dst~ : String)
}

///|
/// Pure equality or disequality between pointer variables.
#derive(Eq, @debug.Debug)
pub(all) enum PureAtom {
  Eq(String, String)
  Neq(String, String)
}

///|
/// Symbolic heap formula `pure /\ spatial` (where `spatial` is a separating conjunction `*`).
pub(all) struct SymbolicHeap {
  pure : Array[PureAtom]
  spatial : Array[HeapAtom]
}

///|
fn build_dsu(
  pure : Array[PureAtom],
) -> (@stltree.DisjointSet, Map[String, Int32], Bool) {
  let dsu = @stltree.DisjointSet::new()
  let ids : Map[String, Int32] = Map([])
  fn id_of(name : String) -> Int32 {
    match ids.get(name) {
      Some(i) => i
      None => {
        let i = dsu.add()
        ids[name] = i
        i
      }
    }
  }
  for p in pure {
    if p is Eq(a, b) {
      let _ = dsu.union(id_of(a), id_of(b))
    }
  }
  let mut consistent = true
  for p in pure {
    if p is Neq(a, b) && dsu.connected(id_of(a), id_of(b)) {
      consistent = false
      break
    }
  }
  (dsu, ids, consistent)
}

///|
/// Separation logic solver for symbolic heaps with aliasing and dangling-pointer detection.
pub struct SlSolver {
  priv tag : Int32
}

///|
/// Create a new `SlSolver`.
pub fn SlSolver::new() -> SlSolver {
  { tag: 0, }
}

///|
/// Check satisfiability of a symbolic heap `pure /\ spatial`.
/// Rejects `nil |-> v`, `x |-> v * y |-> w` when `x = y`, and inconsistent pure equalities.
pub fn SlSolver::check_sat(self : SlSolver, heap : SymbolicHeap) -> Bool {
  let _ = self.tag
  let (dsu, ids, pure_ok) = build_dsu(heap.pure)
  if !pure_ok {
    return false
  }
  let nil_id = ids.get("nil")
  let allocated_roots : Array[Int32] = []
  for atom in heap.spatial {
    match atom {
      Emp => ()
      PointsTo(loc~, ..) => {
        let lid = match ids.get(loc) {
          Some(i) => i
          None => {
            let i = dsu.add()
            ids[loc] = i
            i
          }
        }
        let root = dsu.find(lid)
        // nil cannot be allocated.
        if loc == "nil" || (nil_id is Some(nid) && dsu.find(nid) == root) {
          return false
        }
        // Separating conjunction forbids duplicate allocated locations.
        if allocated_roots.contains(root) {
          return false
        }
        allocated_roots.push(root)
      }
      Lseg(src~, dst~) => {
        let sid = match ids.get(src) {
          Some(i) => i
          None => {
            let i = dsu.add()
            ids[src] = i
            i
          }
        }
        let did = match ids.get(dst) {
          Some(i) => i
          None => {
            let i = dsu.add()
            ids[dst] = i
            i
          }
        }
        // If src != dst, lseg allocates at least one cell at src.
        if dsu.find(sid) != dsu.find(did) {
          let mut must_neq = false
          for p in heap.pure {
            if p is Neq(a, b) {
              let ia = ids.get(a).unwrap_or(-1)
              let ib = ids.get(b).unwrap_or(-1)
              if (ia == sid && ib == did) || (ia == did && ib == sid) {
                must_neq = true
              }
            }
          }
          if must_neq {
            let root = dsu.find(sid)
            if nil_id is Some(nid) && dsu.find(nid) == root {
              return false
            }
            if allocated_roots.contains(root) {
              return false
            }
            allocated_roots.push(root)
          }
        }
      }
    }
  }
  true
}

///|
/// Check whether symbolic heap `lhs` entails `rhs` (`lhs |= rhs`).
pub fn SlSolver::check_entailment(
  self : SlSolver,
  lhs : SymbolicHeap,
  rhs : SymbolicHeap,
) -> Bool {
  if !self.check_sat(lhs) {
    return true
  }
  let (dsu, ids, _) = build_dsu(lhs.pure)
  let rep_of = fn(name : String) -> Int32 {
    match ids.get(name) {
      Some(i) => dsu.find(i)
      None => -1
    }
  }
  for atom in rhs.spatial {
    match atom {
      Emp => ()
      PointsTo(loc~, val~) => {
        let mut matched = false
        for la in lhs.spatial {
          if la is PointsTo(loc=ll, val=lv) &&
            (ll == loc || (rep_of(ll) >= 0 && rep_of(ll) == rep_of(loc))) &&
            (lv == val || (rep_of(lv) >= 0 && rep_of(lv) == rep_of(val))) {
            matched = true
            break
          }
        }
        if !matched {
          return false
        }
      }
      Lseg(src~, dst~) => {
        if src == dst || (rep_of(src) >= 0 && rep_of(src) == rep_of(dst)) {
          continue
        }
        let mut matched = false
        for la in lhs.spatial {
          match la {
            Lseg(src=ls, dst=ld) if ls == src && ld == dst => matched = true
            PointsTo(loc=ll, val=lv) if ll == src && lv == dst => matched = true
            _ => ()
          }
        }
        if !matched {
          return false
        }
      }
    }
  }
  true
}
