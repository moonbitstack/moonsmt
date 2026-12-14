///|
test "DlSolver feasible difference constraints" {
  let dl = @dl.DlSolver::new()
  dl.add_diff("x", "y", 3.0) // x - y <= 3
  dl.add_diff("y", "z", 2.0) // y - z <= 2
  dl.add_lower("z", 1.0) // z >= 1
  dl.add_upper("x", 10.0) // x <= 10
  match dl.check() {
    Sat(model) => {
      let x = model.get("x").unwrap()
      let y = model.get("y").unwrap()
      let z = model.get("z").unwrap()
      assert_true(x - y <= 3.0)
      assert_true(y - z <= 2.0)
      assert_true(z >= 1.0)
      assert_true(x <= 10.0)
    }
    NegativeCycle(_) => fail("expected Sat")
  }
}

///|
test "DlSolver detects negative cycle" {
  let dl = @dl.DlSolver::new()
  dl.add_diff("x", "y", 1.0) // x - y <= 1
  dl.add_diff("y", "z", 2.0) // y - z <= 2
  dl.add_diff("z", "x", -4.0) // z - x <= -4 => sum = -1 < 0
  match dl.check() {
    NegativeCycle(nodes) => {
      assert_true(nodes.contains("x"))
      assert_true(nodes.contains("y"))
      assert_true(nodes.contains("z"))
    }
    Sat(_) => fail("expected NegativeCycle")
  }
}

///|
test "DlSolver dependency SCC clustering" {
  let dl = @dl.DlSolver::new()
  dl.add_diff("a", "b", 0.0)
  dl.add_diff("b", "a", 0.0)
  dl.add_diff("c", "a", 5.0)
  let sccs = dl.dependency_sccs()
  let mut has_ab = false
  for comp in sccs {
    if comp.contains("a") && comp.contains("b") && !comp.contains("c") {
      has_ab = true
    }
  }
  assert_true(has_ab)
}
