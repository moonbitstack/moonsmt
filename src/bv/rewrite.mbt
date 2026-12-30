///|
/// Return the bit-vector mask for `width` bits.
fn bv_width_mask(width : Int32) -> UInt64 {
  if width >= 64 {
    0xFFFF_FFFF_FFFF_FFFFUL
  } else {
    (1UL << width) - 1UL
  }
}

///|
/// Word-level algebraic simplifier reducing bit-vector terms before bit-blasting.
pub fn simplify_bv(pool : @ir.TermPool, tid : @ir.TermId) -> @ir.TermId {
  match pool.node(tid) {
    App(op~, args~, sort~) => {
      let sargs = args.map(a => simplify_bv(pool, a))
      match (op, sort) {
        (BvXor, BitVec(w)) if sargs.length() == 2 => {
          if sargs[0] == sargs[1] {
            return pool.bv_lit(w, 0UL)
          }
          match (pool.node(sargs[0]), pool.node(sargs[1])) {
            (BvLit(val=x, ..), BvLit(val=y, ..)) =>
              return pool.bv_lit(w, (x ^ y) & bv_width_mask(w))
            (_, BvLit(val=0UL, ..)) => return sargs[0]
            (BvLit(val=0UL, ..), _) => return sargs[1]
            _ => ()
          }
        }
        (BvAdd, BitVec(w)) if sargs.length() == 2 =>
          match (pool.node(sargs[0]), pool.node(sargs[1])) {
            (BvLit(val=x, ..), BvLit(val=y, ..)) =>
              return pool.bv_lit(w, (x + y) & bv_width_mask(w))
            (_, BvLit(val=0UL, ..)) => return sargs[0]
            (BvLit(val=0UL, ..), _) => return sargs[1]
            _ => ()
          }
        (BvSub, BitVec(w)) if sargs.length() == 2 => {
          if sargs[0] == sargs[1] {
            return pool.bv_lit(w, 0UL)
          }
          match (pool.node(sargs[0]), pool.node(sargs[1])) {
            (BvLit(val=x, ..), BvLit(val=y, ..)) =>
              return pool.bv_lit(w, (x - y) & bv_width_mask(w))
            (_, BvLit(val=0UL, ..)) => return sargs[0]
            _ => ()
          }
        }
        (BvAnd, BitVec(w)) if sargs.length() == 2 => {
          let all_ones = bv_width_mask(w)
          if sargs[0] == sargs[1] {
            return sargs[0]
          }
          match (pool.node(sargs[0]), pool.node(sargs[1])) {
            (BvLit(val=x, ..), BvLit(val=y, ..)) =>
              return pool.bv_lit(w, x & y & all_ones)
            (_, BvLit(val=0UL, ..)) | (BvLit(val=0UL, ..), _) =>
              return pool.bv_lit(w, 0UL)
            (_, BvLit(val=v, ..)) if v == all_ones => return sargs[0]
            (BvLit(val=v, ..), _) if v == all_ones => return sargs[1]
            _ => ()
          }
        }
        (BvOr, BitVec(w)) if sargs.length() == 2 => {
          let all_ones = bv_width_mask(w)
          if sargs[0] == sargs[1] {
            return sargs[0]
          }
          match (pool.node(sargs[0]), pool.node(sargs[1])) {
            (BvLit(val=x, ..), BvLit(val=y, ..)) =>
              return pool.bv_lit(w, (x | y) & all_ones)
            (_, BvLit(val=0UL, ..)) => return sargs[0]
            (BvLit(val=0UL, ..), _) => return sargs[1]
            (_, BvLit(val=v, ..)) | (BvLit(val=v, ..), _) if v == all_ones =>
              return pool.bv_lit(w, all_ones)
            _ => ()
          }
        }
        (BvMul, BitVec(w)) if sargs.length() == 2 =>
          match (pool.node(sargs[0]), pool.node(sargs[1])) {
            (BvLit(val=x, ..), BvLit(val=y, ..)) =>
              return pool.bv_lit(w, (x * y) & bv_width_mask(w))
            (_, BvLit(val=0UL, ..)) | (BvLit(val=0UL, ..), _) =>
              return pool.bv_lit(w, 0UL)
            (_, BvLit(val=1UL, ..)) => return sargs[0]
            (BvLit(val=1UL, ..), _) => return sargs[1]
            _ => ()
          }
        (BvNot, BitVec(w)) if sargs.length() == 1 =>
          match pool.node(sargs[0]) {
            BvLit(val=x, ..) =>
              return pool.bv_lit(w, (x ^ bv_width_mask(w)) & bv_width_mask(w))
            App(op=BvNot, args=inner, ..) => return inner[0]
            _ => ()
          }
        _ => ()
      }
      pool.app(op, sargs, sort)
    }
    _ => tid
  }
}

///|
/// Estimated clause budget report guiding eager vs. lazy bit-blasting.
pub(all) struct SpaceEstimate {
  clauses : Int32
  prefer_lazy : Bool
}

///|
/// Estimate the number of CNF clauses required to bit-blast `tid`.
pub fn estimate_clauses(
  pool : @ir.TermPool,
  tid : @ir.TermId,
  lazy_threshold~ : Int32 = 4096,
) -> SpaceEstimate {
  let clauses = match pool.node(tid) {
    BoolLit(_)
    | BvLit(_, ..)
    | IntLit(_)
    | RealLit(_)
    | StrLit(_)
    | Var(_, ..) => 0
    Ite(cond~, then_br~, else_br~, sort~) => {
      let w = match sort {
        BitVec(b) => b
        _ => 1
      }
      estimate_clauses(pool, cond, lazy_threshold~).clauses +
      estimate_clauses(pool, then_br, lazy_threshold~).clauses +
      estimate_clauses(pool, else_br, lazy_threshold~).clauses +
      4 * w
    }
    App(op~, args~, sort~) => {
      let w = match sort {
        BitVec(b) => b
        _ =>
          if args.length() > 0 {
            match pool.sort_of(args[0]) {
              BitVec(b) => b
              _ => 1
            }
          } else {
            1
          }
      }
      let mut sub = 0
      for a in args {
        sub = sub + estimate_clauses(pool, a, lazy_threshold~).clauses
      }
      let self_cost = match op {
        BvMul | BvUdiv | BvUrem | BvSdiv | BvSrem => 12 * w * w
        BvAdd | BvSub => 8 * w
        BvAnd | BvOr | BvXor => 4 * w
        _ => 4
      }
      sub + self_cost
    }
    Distinct(args~) => args.length() * args.length()
  }
  { clauses, prefer_lazy: clauses > lazy_threshold, }
}
