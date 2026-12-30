///|
/// A single parsed node line in a Btor2 hardware verification model.
#derive(Eq, @debug.Debug)
pub(all) struct Btor2Node {
  id : Int32
  op : String
  args : Array[Int32]
  raw : String
}

///|
/// Parsed Btor2 word-level transition system specification.
#derive(Eq, @debug.Debug)
pub(all) struct Btor2System {
  nodes : Array[Btor2Node]
  states : Array[Int32]
  inits : Array[(Int32, Int32)]
  nexts : Array[(Int32, Int32)]
  bads : Array[Int32]
  constraints : Array[Int32]
}

///|
fn parse_btor_int(s : String) -> Int32? {
  if s.length() == 0 {
    return None
  }
  let cs = s.to_array()
  let mut neg = false
  let mut i = 0
  if cs[0] == '-' {
    neg = true
    i = 1
  }
  if i >= cs.length() {
    return None
  }
  let mut acc = 0
  while i < cs.length() {
    let c = cs[i]
    if c < '0' || c > '9' {
      return None
    }
    acc = acc * 10 + (c.to_int() - '0'.to_int())
    i = i + 1
  }
  Some(if neg { -acc } else { acc })
}

///|
/// Parse a Btor2 hardware model text into a structured `Btor2System`.
pub fn parse_btor2(input : StringView) -> Btor2System {
  let nodes : Array[Btor2Node] = []
  let states : Array[Int32] = []
  let inits : Array[(Int32, Int32)] = []
  let nexts : Array[(Int32, Int32)] = []
  let bads : Array[Int32] = []
  let constraints : Array[Int32] = []
  for raw_line in input.to_owned().split("\n") {
    let line = raw_line.trim().to_owned()
    if line.length() == 0 || line.has_prefix(";") {
      continue
    }
    let toks : Array[String] = []
    for part in line.split(" ") {
      let t = part.trim().to_owned()
      if t.length() > 0 {
        toks.push(t)
      }
    }
    if toks.length() < 2 {
      continue
    }
    guard parse_btor_int(toks[0]) is Some(id) else { continue }
    let op = toks[1]
    let args : Array[Int32] = []
    for i = 2; i < toks.length(); i = i + 1 {
      if parse_btor_int(toks[i]) is Some(v) {
        args.push(v)
      }
    }
    nodes.push({ id, op, args, raw: line, })
    match op {
      "state" => states.push(id)
      "init" =>
        if args.length() >= 3 {
          inits.push((args[1], args[2]))
        } else if args.length() >= 2 {
          inits.push((args[0], args[1]))
        }
      "next" =>
        if args.length() >= 3 {
          nexts.push((args[1], args[2]))
        } else if args.length() >= 2 {
          nexts.push((args[0], args[1]))
        }
      "bad" => if args.length() >= 1 { bads.push(args[0]) }
      "constraint" => if args.length() >= 1 { constraints.push(args[0]) }
      _ => ()
    }
  }
  { nodes, states, inits, nexts, bads, constraints, }
}

///|
/// Lower a Boolean-state `Btor2System` (including combinational `not`/`and`/`or`/`xor`/`eq`/`ite`
/// gates and `constraint` invariants) to a `TransSystem` and verify it via BMC + IC3/PDR.
pub fn verify_btor2(sys : Btor2System, bound~ : Int32 = 8) -> VerifyResult {
  if sys.states.length() == 0 || sys.bads.length() == 0 {
    return Safe(invariant=[])
  }
  let node_var : Map[Int32, Int32] = Map([])
  for i = 0; i < sys.states.length(); i = i + 1 {
    node_var[sys.states[i]] = i + 1
  }
  let n_states = sys.states.length()
  let mut total_vars = n_states
  let const_val : Map[Int32, Bool] = Map([])
  for node in sys.nodes {
    match node.op {
      "zero" => const_val[node.id] = false
      "one" => const_val[node.id] = true
      _ => ()
    }
  }
  let trans : Array[Array[Int32]] = []
  let aux_defs : Array[Array[Int32]] = []
  fn lit_of(id : Int32) -> Int32? {
    let abs_id = if id < 0 { -id } else { id }
    match node_var.get(abs_id) {
      Some(v) => Some(if id < 0 { -v } else { v })
      None =>
        match const_val.get(abs_id) {
          Some(b) => {
            let eff = if id < 0 { !b } else { b }
            total_vars = total_vars + 1
            let cv = total_vars
            aux_defs.push([if eff { cv } else { -cv }])
            Some(cv)
          }
          None => None
        }
    }
  }
  for node in sys.nodes {
    match node.op {
      "not" if node.args.length() >= 1 => {
        let a_id = if node.args.length() >= 2 {
          node.args[1]
        } else {
          node.args[0]
        }
        if lit_of(a_id) is Some(la) {
          total_vars = total_vars + 1
          let y = total_vars
          node_var[node.id] = y
          aux_defs.push([-y, -la])
          aux_defs.push([y, la])
        }
      }
      "and" | "or" | "xor" | "eq" if node.args.length() >= 2 => {
        let off = if node.args.length() >= 3 { 1 } else { 0 }
        if (lit_of(node.args[off]), lit_of(node.args[off + 1]))
          is (Some(la), Some(lb)) {
          total_vars = total_vars + 1
          let y = total_vars
          node_var[node.id] = y
          match node.op {
            "and" => {
              aux_defs.push([-y, la])
              aux_defs.push([-y, lb])
              aux_defs.push([y, -la, -lb])
            }
            "or" => {
              aux_defs.push([y, -la])
              aux_defs.push([y, -lb])
              aux_defs.push([-y, la, lb])
            }
            "xor" => {
              aux_defs.push([-y, -la, -lb])
              aux_defs.push([-y, la, lb])
              aux_defs.push([y, -la, lb])
              aux_defs.push([y, la, -lb])
            }
            _ => {
              aux_defs.push([-y, -la, lb])
              aux_defs.push([-y, la, -lb])
              aux_defs.push([y, la, lb])
              aux_defs.push([y, -la, -lb])
            }
          }
        }
      }
      "ite" if node.args.length() >= 3 => {
        let off = if node.args.length() >= 4 { 1 } else { 0 }
        if (
            lit_of(node.args[off]),
            lit_of(node.args[off + 1]),
            lit_of(node.args[off + 2]),
          )
          is (Some(c), Some(t), Some(e)) {
          total_vars = total_vars + 1
          let y = total_vars
          node_var[node.id] = y
          aux_defs.push([-c, -y, t])
          aux_defs.push([-c, y, -t])
          aux_defs.push([c, -y, e])
          aux_defs.push([c, y, -e])
        }
      }
      _ => ()
    }
  }
  let init : Array[Array[Int32]] = []
  for c in aux_defs {
    init.push(c)
    trans.push(c)
  }
  for pair in sys.inits {
    if node_var.get(pair.0) is Some(v) && const_val.get(pair.1) is Some(b) {
      init.push([if b { v } else { -v }])
    }
  }
  for cid in sys.constraints {
    if lit_of(cid) is Some(lc) {
      init.push([lc])
      trans.push([lc])
    }
  }
  for pair in sys.nexts {
    if node_var.get(pair.0) is Some(v) {
      let nv = v + total_vars
      if lit_of(pair.1) is Some(src) {
        trans.push([-src, nv])
        trans.push([src, -nv])
      }
    }
  }
  let bad : Array[Array[Int32]] = []
  for bid in sys.bads {
    if lit_of(bid) is Some(lb) {
      bad.push([lb])
    }
  }
  let ts : TransSystem = { num_vars: total_vars, init, trans, bad, }
  let res = bmc(ts, bound)
  if res is Unsafe(_) {
    return res
  }
  ic3_pdr(ts, max_frames=bound)
}
