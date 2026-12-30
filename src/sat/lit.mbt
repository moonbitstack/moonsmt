///|
/// Literal encoding: positive literal `2 * var`, negative literal `2 * var + 1` (var >= 1).
pub type Lit = Int32

///|
/// Encode variable `v` as a positive internal literal.
pub fn pos_lit(v : Int32) -> Lit {
  v * 2
}

///|
/// Encode variable `v` as a negative internal literal.
pub fn neg_lit(v : Int32) -> Lit {
  v * 2 + 1
}

///|
/// Return the variable index encoded by `l`.
pub fn lit_var(l : Lit) -> Int32 {
  l / 2
}

///|
/// Return `true` when `l` is a negative literal.
pub fn lit_sign(l : Lit) -> Bool {
  l % 2 == 1
}

///|
/// Return the complement of literal `l`.
pub fn lit_neg(l : Lit) -> Lit {
  l ^ 1
}

///|
/// Convert signed DIMACS-style literal (`+v` / `-v`, `v >= 1`) to internal `Lit`.
pub fn lit_from_dimacs(d : Int32) -> Lit {
  if d > 0 {
    pos_lit(d)
  } else {
    neg_lit(-d)
  }
}

///|
/// Convert an internal literal back to signed DIMACS form.
pub fn lit_to_dimacs(l : Lit) -> Int32 {
  let v = lit_var(l)
  if lit_sign(l) {
    -v
  } else {
    v
  }
}

///|
/// Outcome of `CdclSolver::solve`.
#derive(Eq, @debug.Debug)
pub(all) enum SatResult {
  Sat(Array[Bool])
  Unsat
  Unknown
}

///|
priv struct Clause {
  lits : Array[Lit]
  learnt : Bool
  lbd : Int32
  mut locked : Bool
  proof_id : Int32
}

///|
/// Recorded LRAT proof addition step produced by the CDCL solver.
#derive(Eq, @debug.Debug)
pub(all) struct LratEntry {
  id : Int32
  clause : Array[Int32]
  hints : Array[Int32]
}

///|
/// Compute the Literal Block Distance (LBD / glue) of `lits` given decision levels.
pub fn compute_lbd(lits : Array[Lit], level : Array[Int32]) -> Int32 {
  let seen : Map[Int32, Bool] = Map([])
  let mut count = 0
  for l in lits {
    let lv = level[lit_var(l)]
    if lv > 0 && !seen.contains(lv) {
      seen[lv] = true
      count = count + 1
    }
  }
  count
}

///|
/// Compute the `i`-th term (1-indexed) of the Luby restart sequence (1, 1, 2, 1, 1, 2, 4, ...).
pub fn luby(i : Int32) -> Int32 {
  let mut size = 1
  let mut seq = 0
  while size < i + 1 {
    seq = seq + 1
    size = 2 * size + 1
  }
  let mut k = i
  let mut s = size
  while s - 1 != k {
    s = (s - 1) / 2
    seq = seq - 1
    k = k % s
  }
  1 << seq
}
