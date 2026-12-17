///|
/// Difference logic constraint `lhs - rhs <= bound`.
#derive(Eq, @debug.Debug)
pub(all) struct DiffConstraint {
  lhs : String
  rhs : String
  bound : Double
}

///|
/// Result of checking a difference logic system via `@moongraph/path.bellman_ford`.
#derive(Eq, @debug.Debug)
pub(all) enum DlResult {
  Sat(Map[String, Double])
  NegativeCycle(Array[String])
}

///|
/// Difference logic solver (`QF_IDL` / `QF_RDL`) backed by `@moongraph`.
pub struct DlSolver {
  priv constraints : Array[DiffConstraint]
  priv var_ids : Map[String, Int32]
  priv var_names : Array[String]
}

///|
/// Create an empty difference-logic solver.
pub fn DlSolver::new() -> DlSolver {
  { constraints: [], var_ids: Map([]), var_names: [], }
}

///|
fn DlSolver::intern(self : DlSolver, name : String) -> Int32 {
  match self.var_ids.get(name) {
    Some(id) => id
    None => {
      let id = self.var_names.length()
      self.var_ids[name] = id
      self.var_names.push(name)
      id
    }
  }
}

///|
/// Add `lhs - rhs <= bound`.
pub fn DlSolver::add_diff(
  self : DlSolver,
  lhs : String,
  rhs : String,
  bound : Double,
) -> Unit {
  let _ = self.intern(lhs)
  let _ = self.intern(rhs)
  self.constraints.push({ lhs, rhs, bound, })
}

///|
/// Add `v <= bound` (encoded as `v - __zero <= bound`).
pub fn DlSolver::add_upper(self : DlSolver, v : String, bound : Double) -> Unit {
  self.add_diff(v, "__zero", bound)
}

///|
/// Add `v >= bound` (encoded as `__zero - v <= -bound`).
pub fn DlSolver::add_lower(self : DlSolver, v : String, bound : Double) -> Unit {
  self.add_diff("__zero", v, -bound)
}

///|
/// Check feasibility using Bellman-Ford shortest paths and negative cycle detection.
pub fn DlSolver::check(self : DlSolver) -> DlResult {
  let graph : @moongraph.Graph[String, Double] = @moongraph.Graph::new(
    directed=true,
  )
  let src = graph.add_node("__src")
  let node_of : Array[Int32] = []
  for name in self.var_names {
    let nid = graph.add_node(name)
    node_of.push(nid)
    let _ = graph.add_edge(src, nid, 0.0)
  }
  for c in self.constraints {
    let u = node_of[self.var_ids.get(c.rhs).unwrap()]
    let v = node_of[self.var_ids.get(c.lhs).unwrap()]
    let _ = graph.add_edge(u, v, c.bound)
  }
  let paths = @gpath.bellman_ford(graph, src, weight=eid => graph.edge_data(eid)) catch {
    @moongraph.Refused::Cycle(nodes~) => {
      let names : Array[String] = []
      for nid in nodes {
        let name = graph.node_data(nid)
        if name != "__src" && name != "__zero" {
          names.push(name)
        }
      }
      return NegativeCycle(names)
    }
    _ => return NegativeCycle([])
  }
  let zero_shift = match self.var_ids.get("__zero") {
    Some(zi) => paths.distance[node_of[zi]].unwrap_or(0.0)
    None => 0.0
  }
  let model : Map[String, Double] = Map([])
  for i = 0; i < self.var_names.length(); i = i + 1 {
    let name = self.var_names[i]
    if name != "__zero" {
      let d = paths.distance[node_of[i]].unwrap_or(0.0) - zero_shift
      model[name] = d
    }
  }
  Sat(model)
}

///|
/// Compute strongly connected components of the difference constraint dependency graph.
pub fn DlSolver::dependency_sccs(self : DlSolver) -> Array[Array[String]] {
  let graph : @moongraph.Graph[String, Unit] = @moongraph.Graph::new(
    directed=true,
  )
  let node_of : Array[Int32] = []
  for name in self.var_names {
    node_of.push(graph.add_node(name))
  }
  for c in self.constraints {
    let u = node_of[self.var_ids.get(c.rhs).unwrap()]
    let v = node_of[self.var_ids.get(c.lhs).unwrap()]
    let _ = graph.add_edge(u, v, ())
  }
  let raw_sccs = @gcomp.scc(graph)
  let out : Array[Array[String]] = []
  for comp in raw_sccs {
    let names : Array[String] = []
    for nid in comp {
      let name = graph.node_data(nid)
      if name != "__zero" {
        names.push(name)
      }
    }
    if names.length() > 0 {
      out.push(names)
    }
  }
  out
}
