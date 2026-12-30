///|
fn extract_cube(model : Array[Bool], n : Int32) -> Array[Int32] {
  let cube : Array[Int32] = []
  for v = 1; v <= n; v = v + 1 {
    let val = if v < model.length() { model[v] } else { false }
    cube.push(if val { v } else { -v })
  }
  cube
}

///|
fn clause_subsumes(a : Array[Int32], b : Array[Int32]) -> Bool {
  if a.length() > b.length() {
    return false
  }
  for l in a {
    if !b.contains(l) {
      return false
    }
  }
  true
}

///|
fn clause_satisfied_by_init(sys : TransSystem, clause : Array[Int32]) -> Bool {
  let cs = sys.init.copy()
  for l in clause {
    cs.push([-l])
  }
  check_cnf_unsat(sys.num_vars, cs)
}

///|
fn generalize_clause(
  sys : TransSystem,
  frame : Array[Array[Int32]],
  clause : Array[Int32],
) -> Array[Int32] {
  let n = sys.num_vars
  let cur = clause.copy()
  let mut i = 0
  while i < cur.length() && cur.length() > 1 {
    let cand : Array[Int32] = []
    for j = 0; j < cur.length(); j = j + 1 {
      if j != i {
        cand.push(cur[j])
      }
    }
    if clause_satisfied_by_init(sys, cand) {
      let cs = frame.copy()
      cs.push(cand)
      for tr in sys.trans {
        cs.push(tr)
      }
      for l in shift_clause(cand, n) {
        cs.push([-l])
      }
      if check_cnf_unsat(2 * n, cs) {
        cur.clear()
        for l in cand {
          cur.push(l)
        }
        continue
      }
    }
    i = i + 1
  }
  cur
}

///|
/// Check whether `frame_i && trans && !clause'` is UNSAT (relative inductiveness).
fn relative_inductive(
  sys : TransSystem,
  frame : Array[Array[Int32]],
  clause : Array[Int32],
) -> Array[Bool]? {
  let n = sys.num_vars
  let cs = frame.copy()
  for tr in sys.trans {
    cs.push(tr)
  }
  for l in shift_clause(clause, n) {
    cs.push([-l])
  }
  check_cnf_model(2 * n, cs)
}

///|
fn add_clause_to_frame(
  frame : Array[Array[Int32]],
  clause : Array[Int32],
) -> Unit {
  for existing in frame {
    if clause_subsumes(existing, clause) {
      return
    }
  }
  frame.push(clause)
}

///|
/// IC3 / PDR property-directed reachability invariant synthesizer.
/// Maintains monotone frames `F_0 ... F_k`, blocks bad-state predecessor cubes
/// with inductive generalization, and checks frame convergence (`F_i == F_{i+1}`).
/// Every returned `Safe(invariant)` is independently verified via `verify_inductive_invariant`.
pub fn ic3_pdr(sys : TransSystem, max_frames~ : Int32 = 8) -> VerifyResult {
  let n = sys.num_vars
  if bmc(sys, 0) is Unsafe(trace~) {
    return Unsafe(trace~)
  }
  if max_frames <= 0 {
    return Unknown
  }
  // Frame 0 is init; frames[1..] are over-approximations of reachable states.
  let frames : Array[Array[Array[Int32]]] = [sys.init.copy()]
  for k = 1; k <= max_frames; k = k + 1 {
    frames.push([])
    // Proof obligation loop: block all bad states reachable in frame k.
    let mut blocked_ok = false
    for _step = 0; _step < 64; _step = _step + 1 {
      let query = frames[k].copy()
      for bc in sys.bad {
        query.push(bc)
      }
      guard check_cnf_model(n, query) is Some(bad_model) else {
        blocked_ok = true
        break
      }
      let bad_cube = extract_cube(bad_model, n)
      // Recursively block bad_cube at level k.
      let stack : Array[(Int32, Array[Int32])] = [(k, bad_cube)]
      while stack.length() > 0 {
        let (lvl, cube) = stack[stack.length() - 1]
        if lvl == 0 {
          if bmc(sys, k) is Unsafe(trace~) {
            return Unsafe(trace~)
          }
          return Unknown
        }
        let clause = cube.map(l => -l)
        if !clause_satisfied_by_init(sys, clause) {
          if bmc(sys, k) is Unsafe(trace~) {
            return Unsafe(trace~)
          }
          return Unknown
        }
        match relative_inductive(sys, frames[lvl - 1], clause) {
          None => {
            let _ = stack.pop()
            let gen = generalize_clause(sys, frames[lvl - 1], clause)
            for i = 1; i <= lvl; i = i + 1 {
              add_clause_to_frame(frames[i], gen)
            }
          }
          Some(pred_model) => {
            let pred_cube = extract_cube(pred_model, n)
            stack.push((lvl - 1, pred_cube))
          }
        }
      }
    }
    if !blocked_ok {
      continue
    }
    // Propagate clauses forward and check convergence F_i == F_{i+1}.
    for i = 1; i < k; i = i + 1 {
      let mut all_pushed = frames[i].length() > 0
      for cl in frames[i] {
        if relative_inductive(sys, frames[i], cl) is None {
          add_clause_to_frame(frames[i + 1], cl)
        } else {
          all_pushed = false
        }
      }
      if all_pushed && verify_inductive_invariant(sys, frames[i]) {
        return Safe(invariant=frames[i])
      }
    }
    if verify_inductive_invariant(sys, frames[k]) {
      return Safe(invariant=frames[k])
    }
  }
  if bmc(sys, max_frames) is Unsafe(trace~) {
    return Unsafe(trace~)
  }
  Unknown
}
