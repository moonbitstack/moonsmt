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
/// Lower a Boolean-state `Btor2System` to a `TransSystem` and verify it via BMC + IC3/PDR.
pub fn verify_btor2(sys : Btor2System, bound~ : Int32 = 8) -> VerifyResult {
  if sys.states.length() == 0 || sys.bads.length() == 0 {
    return Safe(invariant=[])
  }
  let state_idx : Map[Int32, Int32] = Map([])
  for i = 0; i < sys.states.length(); i = i + 1 {
    state_idx[sys.states[i]] = i + 1
  }
  let n = sys.states.length()
  let const_val : Map[Int32, Bool] = Map([])
  for node in sys.nodes {
    match node.op {
      "zero" => const_val[node.id] = false
      "one" => const_val[node.id] = true
      _ => ()
    }
  }
  let init : Array[Array[Int32]] = []
  for pair in sys.inits {
    if state_idx.get(pair.0) is Some(v) && const_val.get(pair.1) is Some(b) {
      init.push([if b { v } else { -v }])
    }
  }
  let trans : Array[Array[Int32]] = []
  for pair in sys.nexts {
    if state_idx.get(pair.0) is Some(v) {
      let nv = v + n
      if state_idx.get(pair.1) is Some(src) {
        trans.push([-src, nv])
        trans.push([src, -nv])
      } else if const_val.get(pair.1) is Some(b) {
        trans.push([if b { nv } else { -nv }])
      }
    }
  }
  let bad : Array[Array[Int32]] = []
  for bid in sys.bads {
    let abs_b = if bid < 0 { -bid } else { bid }
    if state_idx.get(abs_b) is Some(v) {
      bad.push([if bid < 0 { -v } else { v }])
    } else if const_val.get(abs_b) is Some(b) {
      let eff = if bid < 0 { !b } else { b }
      if eff {
        bad.push([])
      }
    }
  }
  let ts : TransSystem = { num_vars: n, init, trans, bad, }
  let res = bmc(ts, bound)
  if res is Unsafe(_) {
    return res
  }
  ic3_pdr(ts, max_frames=bound)
}
