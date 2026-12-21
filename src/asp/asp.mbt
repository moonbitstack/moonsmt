///|
/// A normal ASP rule `head :- pos_body, not neg_body.` (`head = 0` encodes an integrity constraint).
pub(all) struct AspRule {
  head : Int32
  pos : Array[Int32]
  neg : Array[Int32]
}

///|
/// An answer-set program represented by integer atom IDs `1..=num_atoms`.
pub(all) struct AspProgram {
  num_atoms : Int32
  rules : Array[AspRule]
}

///|
fn parse_i32_tok(s : String) -> Int32 {
  let mut neg = false
  let mut start = 0
  let cs = s.to_array()
  if cs.length() > 0 && cs[0] == '-' {
    neg = true
    start = 1
  }
  let mut acc = 0
  for i = start; i < cs.length(); i = i + 1 {
    if cs[i] >= '0' && cs[i] <= '9' {
      acc = acc * 10 + (cs[i].to_int() - '0'.to_int())
    }
  }
  if neg {
    -acc
  } else {
    acc
  }
}

///|
/// Parse a minimal ASPIF v1 program text into an `AspProgram`.
pub fn parse_aspif(text : StringView) -> AspProgram {
  let rules : Array[AspRule] = []
  let mut max_atom = 0
  for line_view in text.split("\n") {
    let line = line_view.to_owned().trim().to_owned()
    if line.length() == 0 || line == "0" || line.has_prefix("asp ") {
      continue
    }
    let toks : Array[String] = []
    for tok_view in line.split(" ") {
      let t = tok_view.to_owned().trim().to_owned()
      if t.length() > 0 {
        toks.push(t)
      }
    }
    // ASPIF normal rule: 1 0 <nhead> <head> 0 <nbody> <lit...>
    if toks.length() >= 6 && toks[0] == "1" {
      let nhead = parse_i32_tok(toks[2])
      let head = if nhead > 0 { parse_i32_tok(toks[3]) } else { 0 }
      if head > max_atom {
        max_atom = head
      }
      let body_idx = 3 + nhead + 1
      let pos : Array[Int32] = []
      let neg : Array[Int32] = []
      if body_idx < toks.length() {
        let nbody = parse_i32_tok(toks[body_idx])
        for k = 0; k < nbody && body_idx + 1 + k < toks.length(); k = k + 1 {
          let lit = parse_i32_tok(toks[body_idx + 1 + k])
          if lit > 0 {
            pos.push(lit)
            if lit > max_atom {
              max_atom = lit
            }
          } else if lit < 0 {
            let a = -lit
            neg.push(a)
            if a > max_atom {
              max_atom = a
            }
          }
        }
      }
      rules.push({ head, pos, neg, })
    }
  }
  { num_atoms: max_atom, rules, }
}

///|
/// Verify whether candidate model `model` is a stable model (Gelfond-Lifschitz reduct least fixpoint).
pub fn is_stable_model(prog : AspProgram, model : Array[Bool]) -> Bool {
  // Check integrity constraints.
  for r in prog.rules {
    let mut body_true = true
    for p in r.pos {
      if p >= model.length() || !model[p] {
        body_true = false
        break
      }
    }
    if body_true {
      for n in r.neg {
        if n < model.length() && model[n] {
          body_true = false
          break
        }
      }
    }
    if r.head == 0 {
      if body_true {
        return false
      }
    } else if body_true && (r.head >= model.length() || !model[r.head]) {
      return false
    }
  }
  // Compute least fixpoint of the Gelfond-Lifschitz reduct P^M.
  let derived = Array::make(prog.num_atoms + 1, false)
  let mut changed = true
  while changed {
    changed = false
    for r in prog.rules {
      if r.head == 0 {
        continue
      }
      let mut neg_ok = true
      for n in r.neg {
        if n < model.length() && model[n] {
          neg_ok = false
          break
        }
      }
      if !neg_ok {
        continue
      }
      let mut pos_ok = true
      for p in r.pos {
        if p >= derived.length() || !derived[p] {
          pos_ok = false
          break
        }
      }
      if pos_ok && !derived[r.head] {
        derived[r.head] = true
        changed = true
      }
    }
  }
  for a = 1; a <= prog.num_atoms; a = a + 1 {
    let mv = if a < model.length() { model[a] } else { false }
    if derived[a] != mv {
      return false
    }
  }
  true
}

///|
/// Enumerate stable models of `prog` (up to `limit`) via Clark completion + loop-formula blocking.
pub fn solve_stable_models(
  prog : AspProgram,
  limit~ : Int32 = 16,
) -> Array[Array[Int32]] {
  let base_clauses : Array[Array[Int32]] = []
  let mut next_aux = prog.num_atoms + 1
  let rules_for : Map[Int32, Array[Int32]] = Map([])
  for r in prog.rules {
    if r.head == 0 {
      let c : Array[Int32] = []
      for p in r.pos {
        c.push(-p)
      }
      for n in r.neg {
        c.push(n)
      }
      base_clauses.push(c)
    } else {
      let body_lit = next_aux
      next_aux = next_aux + 1
      let all_clause : Array[Int32] = [body_lit]
      for p in r.pos {
        base_clauses.push([-body_lit, p])
        all_clause.push(-p)
      }
      for n in r.neg {
        base_clauses.push([-body_lit, -n])
        all_clause.push(n)
      }
      base_clauses.push(all_clause)
      base_clauses.push([-body_lit, r.head])
      match rules_for.get(r.head) {
        Some(xs) => xs.push(body_lit)
        None => rules_for[r.head] = [body_lit]
      }
    }
  }
  // Clark completion: head -> OR(bodies defining head)
  for a = 1; a <= prog.num_atoms; a = a + 1 {
    match rules_for.get(a) {
      Some(bodies) => {
        let c : Array[Int32] = [-a]
        for b in bodies {
          c.push(b)
        }
        base_clauses.push(c)
      }
      None => base_clauses.push([-a])
    }
  }
  let models : Array[Array[Int32]] = []
  let blocked : Array[Array[Int32]] = []
  let mut steps = 0
  while models.length() < limit && steps < 256 {
    steps = steps + 1
    let solver = @sat.CdclSolver::new()
    solver.ensure_vars(next_aux - 1)
    let mut ok = true
    for c in base_clauses {
      if !solver.add_clause_dimacs(c) {
        ok = false
        break
      }
    }
    if !ok {
      break
    }
    for b in blocked {
      if !solver.add_clause_dimacs(b) {
        ok = false
        break
      }
    }
    if !ok {
      break
    }
    guard solver.solve() is @sat.Sat(m) else { break }
    let trimmed : Array[Bool] = [false]
    for a = 1; a <= prog.num_atoms; a = a + 1 {
      trimmed.push(if a < m.length() { m[a] } else { false })
    }
    if is_stable_model(prog, trimmed) {
      let atoms : Array[Int32] = []
      for a = 1; a <= prog.num_atoms; a = a + 1 {
        if trimmed[a] {
          atoms.push(a)
        }
      }
      models.push(atoms)
    }
    let block : Array[Int32] = []
    for a = 1; a <= prog.num_atoms; a = a + 1 {
      block.push(if trimmed[a] { -a } else { a })
    }
    blocked.push(block)
  }
  models
}
