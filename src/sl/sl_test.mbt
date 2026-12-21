///|
test "SlSolver checks aliasing, nil allocation and entailment" {
  let s = @sl.SlSolver::new()
  // x |-> a * y |-> b /\ x = y is UNSAT (double allocation)
  assert_false(
    s.check_sat({
      pure: [Eq("x", "y")],
      spatial: [PointsTo(loc="x", val="a"), PointsTo(loc="y", val="b")],
    }),
  )
  // nil |-> a is UNSAT
  assert_false(
    s.check_sat({ pure: [], spatial: [PointsTo(loc="nil", val="a")], }),
  )
  // x |-> y |= lseg(x, y)
  assert_true(
    s.check_entailment({ pure: [], spatial: [PointsTo(loc="x", val="y")], }, {
      pure: [],
      spatial: [Lseg(src="x", dst="y")],
    }),
  )
}
