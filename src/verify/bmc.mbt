///|
/// Symbolic finite-state transition system defined over Boolean state variables `1..=num_vars`.
/// `init` constrains step 0; `trans` relates current state `v` to next state `v + num_vars`;
/// `bad` encodes states violating the safety property (safe iff `bad` is unreachable).
pub(all) struct TransSystem {
  num_vars : Int32
  init : Array[Array[Int32]]
  trans : Array[Array[Int32]]
  bad : Array[Array[Int32]]
}

///|
/// Result of verifying a safety property on a `TransSystem`.
#derive(Eq, @debug.Debug)
pub(all) enum VerifyResult {
  Safe(invariant~ : Array[Array[Int32]])
  Unsafe(trace~ : Array[Array[Bool]])
  Unknown
}

///|
fn shift_clause(clause : Array[Int32], offset : Int32) -> Array[Int32] {
  clause.map(l => if l > 0 { l + offset } else { l - offset })
}

///|
fn check_cnf_unsat(num_vars : Int32, clauses : Array[Array[Int32]]) -> Bool {
  let s = @sat.CdclSolver::new()
  s.ensure_vars(num_vars)
  for c in clauses {
    if !s.add_clause_dimacs(c) {
      return true
    }
  }
  s.solve() is @sat.Unsat
}

///|
fn check_cnf_model(
  num_vars : Int32,
  clauses : Array[Array[Int32]],
) -> Array[Bool]? {
  let s = @sat.CdclSolver::new()
  s.ensure_vars(num_vars)
  for c in clauses {
    if !s.add_clause_dimacs(c) {
      return None
    }
  }
  match s.solve() {
    @sat.Sat(m) => Some(m)
    _ => None
  }
}

///|
/// Bounded Model Checking (BMC) searching for a counterexample trace of length up to `bound`.
pub fn bmc(sys : TransSystem, bound : Int32) -> VerifyResult {
  let n = sys.num_vars
  for k = 0; k <= bound; k = k + 1 {
    let solver = @sat.CdclSolver::new()
    solver.ensure_vars((k + 1) * n)
    for c in sys.init {
      if !solver.add_clause_dimacs(c) {
        return Safe(invariant=[])
      }
    }
    let mut step_unsat = false
    for step = 0; step < k; step = step + 1 {
      let off = step * n
      for c in sys.trans {
        if !solver.add_clause_dimacs(shift_clause(c, off)) {
          step_unsat = true
          break
        }
      }
      if step_unsat {
        break
      }
    }
    if step_unsat {
      continue
    }
    let bad_off = k * n
    let mut bad_unsat = false
    for c in sys.bad {
      if !solver.add_clause_dimacs(shift_clause(c, bad_off)) {
        bad_unsat = true
        break
      }
    }
    if bad_unsat {
      continue
    }
    if solver.solve() is @sat.Sat(m) {
      let trace : Array[Array[Bool]] = []
      for step = 0; step <= k; step = step + 1 {
        let row : Array[Bool] = []
        let off = step * n
        for v = 1; v <= n; v = v + 1 {
          row.push(if off + v < m.length() { m[off + v] } else { false })
        }
        trace.push(row)
      }
      return Unsafe(trace~)
    }
  }
  Unknown
}

///|
/// Independently verify that `inv` is an inductive safe invariant:
/// (1) Initiation: `init => inv`, (2) Consecution: `inv && trans => inv'`, (3) Safety: `inv => !bad`.
pub fn verify_inductive_invariant(
  sys : TransSystem,
  inv : Array[Array[Int32]],
) -> Bool {
  let n = sys.num_vars
  for ic in inv {
    let cs : Array[Array[Int32]] = sys.init.copy()
    for l in ic {
      cs.push([-l])
    }
    if !check_cnf_unsat(n, cs) {
      return false
    }
  }
  for ic in inv {
    let cs : Array[Array[Int32]] = inv.copy()
    for c in sys.trans {
      cs.push(c)
    }
    for l in shift_clause(ic, n) {
      cs.push([-l])
    }
    if !check_cnf_unsat(2 * n, cs) {
      return false
    }
  }
  let cs : Array[Array[Int32]] = inv.copy()
  for c in sys.bad {
    cs.push(c)
  }
  check_cnf_unsat(n, cs)
}

///|
/// Check safety using k-induction (base check up to `k - 1` + inductive step).
pub fn k_induction(sys : TransSystem, k : Int32) -> VerifyResult {
  if bmc(sys, k - 1) is Unsafe(trace~) {
    return Unsafe(trace~)
  }
  let n = sys.num_vars
  let cs : Array[Array[Int32]] = []
  let neg_bad : Array[Int32] = []
  for bc in sys.bad {
    if bc.length() == 1 {
      neg_bad.push(-bc[0])
    }
  }
  for step = 0; step < k; step = step + 1 {
    let off = step * n
    for c in sys.trans {
      cs.push(shift_clause(c, off))
    }
    if neg_bad.length() > 0 {
      cs.push(shift_clause(neg_bad, off))
    }
  }
  let bad_off = k * n
  for c in sys.bad {
    cs.push(shift_clause(c, bad_off))
  }
  if check_cnf_unsat((k + 1) * n, cs) {
    let inv : Array[Array[Int32]] = []
    if neg_bad.length() > 0 {
      inv.push(neg_bad)
    }
    Safe(invariant=inv)
  } else {
    Unknown
  }
}
