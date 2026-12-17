///|
/// Bit-blasting encoder lowering `QF_BV` expressions into a `@sat.CdclSolver`.
pub struct BvEncoder {
  sat : @sat.CdclSolver
  priv cache : Map[Int32, Array[Int32]] // TermId -> LSB-first DIMACS var/lit array
  priv const_true : Int32
  priv const_false : Int32
}

///|
/// Create an encoder bound to a CDCL solver, initializing its constant literals.
pub fn BvEncoder::new(sat : @sat.CdclSolver) -> BvEncoder {
  let t = sat.new_var()
  let _ = sat.add_clause_dimacs([t])
  { sat, cache: Map([]), const_true: t, const_false: -t, }
}

///|
fn BvEncoder::fresh_lit(self : BvEncoder) -> Int32 {
  self.sat.new_var()
}

///|
fn BvEncoder::mk_and(self : BvEncoder, a : Int32, b : Int32) -> Int32 {
  let z = self.fresh_lit()
  let _ = self.sat.add_clause_dimacs([-z, a])
  let _ = self.sat.add_clause_dimacs([-z, b])
  let _ = self.sat.add_clause_dimacs([z, -a, -b])
  z
}

///|
fn BvEncoder::mk_or(self : BvEncoder, a : Int32, b : Int32) -> Int32 {
  let z = self.fresh_lit()
  let _ = self.sat.add_clause_dimacs([z, -a])
  let _ = self.sat.add_clause_dimacs([z, -b])
  let _ = self.sat.add_clause_dimacs([-z, a, b])
  z
}

///|
fn BvEncoder::mk_xor(self : BvEncoder, a : Int32, b : Int32) -> Int32 {
  let z = self.fresh_lit()
  let _ = self.sat.add_clause_dimacs([-z, -a, -b])
  let _ = self.sat.add_clause_dimacs([-z, a, b])
  let _ = self.sat.add_clause_dimacs([z, -a, b])
  let _ = self.sat.add_clause_dimacs([z, a, -b])
  z
}

///|
fn BvEncoder::mk_ite(
  self : BvEncoder,
  c : Int32,
  t : Int32,
  e : Int32,
) -> Int32 {
  let z = self.fresh_lit()
  let _ = self.sat.add_clause_dimacs([-c, -t, z])
  let _ = self.sat.add_clause_dimacs([-c, t, -z])
  let _ = self.sat.add_clause_dimacs([c, -e, z])
  let _ = self.sat.add_clause_dimacs([c, e, -z])
  z
}

///|
fn BvEncoder::mk_eq_bits(
  self : BvEncoder,
  xs : Array[Int32],
  ys : Array[Int32],
) -> Int32 {
  let mut acc = self.const_true
  for i = 0; i < xs.length(); i = i + 1 {
    let bit_eq = -self.mk_xor(xs[i], ys[i])
    acc = self.mk_and(acc, bit_eq)
  }
  acc
}

///|
fn BvEncoder::mk_add(
  self : BvEncoder,
  xs : Array[Int32],
  ys : Array[Int32],
  carry_in : Int32,
) -> Array[Int32] {
  let out : Array[Int32] = []
  let mut c = carry_in
  for i = 0; i < xs.length(); i = i + 1 {
    let axb = self.mk_xor(xs[i], ys[i])
    let sum = self.mk_xor(axb, c)
    let c1 = self.mk_and(xs[i], ys[i])
    let c2 = self.mk_and(c, axb)
    c = self.mk_or(c1, c2)
    out.push(sum)
  }
  out
}

///|
fn BvEncoder::mk_ult(
  self : BvEncoder,
  xs : Array[Int32],
  ys : Array[Int32],
) -> Int32 {
  // xs < ys iff there is a borrow out of xs - ys
  let mut borrow = self.const_false
  for i = 0; i < xs.length(); i = i + 1 {
    let nxb = self.mk_and(-xs[i], ys[i])
    let eqb = self.mk_and(-self.mk_xor(xs[i], ys[i]), borrow)
    borrow = self.mk_or(nxb, eqb)
  }
  borrow
}

///|
/// Encode a bitvector term into LSB-first DIMACS literals.
pub fn BvEncoder::encode_bv(
  self : BvEncoder,
  pool : @ir.TermPool,
  tid : @ir.TermId,
) -> Array[Int32] {
  if self.cache.get(tid) is Some(bits) {
    return bits
  }
  let res : Array[Int32] = match pool.node(tid) {
    BvLit(width~, val~) => {
      let arr : Array[Int32] = []
      for i = 0; i < width; i = i + 1 {
        let bit = ((val >> i) & 1UL) == 1UL
        arr.push(if bit { self.const_true } else { self.const_false })
      }
      arr
    }
    Var(sort=BitVec(w), ..) => {
      let arr : Array[Int32] = []
      for _i = 0; _i < w; _i = _i + 1 {
        arr.push(self.fresh_lit())
      }
      arr
    }
    Ite(cond~, then_br~, else_br~, ..) => {
      let c = self.encode_bool(pool, cond)
      let ts = self.encode_bv(pool, then_br)
      let es = self.encode_bv(pool, else_br)
      let arr : Array[Int32] = []
      for i = 0; i < ts.length(); i = i + 1 {
        arr.push(self.mk_ite(c, ts[i], es[i]))
      }
      arr
    }
    App(op~, args~, ..) =>
      match op {
        BvNot => self.encode_bv(pool, args[0]).map(l => -l)
        BvAnd => {
          let xs = self.encode_bv(pool, args[0])
          let ys = self.encode_bv(pool, args[1])
          let out : Array[Int32] = []
          for i = 0; i < xs.length(); i = i + 1 {
            out.push(self.mk_and(xs[i], ys[i]))
          }
          out
        }
        BvOr => {
          let xs = self.encode_bv(pool, args[0])
          let ys = self.encode_bv(pool, args[1])
          let out : Array[Int32] = []
          for i = 0; i < xs.length(); i = i + 1 {
            out.push(self.mk_or(xs[i], ys[i]))
          }
          out
        }
        BvXor => {
          let xs = self.encode_bv(pool, args[0])
          let ys = self.encode_bv(pool, args[1])
          let out : Array[Int32] = []
          for i = 0; i < xs.length(); i = i + 1 {
            out.push(self.mk_xor(xs[i], ys[i]))
          }
          out
        }
        BvAdd => {
          let xs = self.encode_bv(pool, args[0])
          let ys = self.encode_bv(pool, args[1])
          self.mk_add(xs, ys, self.const_false)
        }
        BvSub => {
          let xs = self.encode_bv(pool, args[0])
          let ys = self.encode_bv(pool, args[1]).map(l => -l)
          self.mk_add(xs, ys, self.const_true)
        }
        BvMul => {
          let xs = self.encode_bv(pool, args[0])
          let ys = self.encode_bv(pool, args[1])
          let w = xs.length()
          let mut acc = Array::make(w, self.const_false)
          for i = 0; i < w; i = i + 1 {
            let shifted : Array[Int32] = []
            for j = 0; j < w; j = j + 1 {
              if j < i {
                shifted.push(self.const_false)
              } else {
                shifted.push(self.mk_and(xs[j - i], ys[i]))
              }
            }
            acc = self.mk_add(acc, shifted, self.const_false)
          }
          acc
        }
        BvConcat => {
          let hi = self.encode_bv(pool, args[0])
          let lo = self.encode_bv(pool, args[1])
          let out = lo.copy()
          for b in hi {
            out.push(b)
          }
          out
        }
        BvExtract(hi~, lo~) => {
          let xs = self.encode_bv(pool, args[0])
          let out : Array[Int32] = []
          for i = lo; i <= hi; i = i + 1 {
            out.push(xs[i])
          }
          out
        }
        _ => []
      }
    _ => []
  }
  self.cache[tid] = res
  res
}

///|
/// Encode a boolean formula (with embedded bitvector atoms) into a DIMACS literal.
pub fn BvEncoder::encode_bool(
  self : BvEncoder,
  pool : @ir.TermPool,
  tid : @ir.TermId,
) -> Int32 {
  if self.cache.get(tid) is Some(bits) && bits.length() == 1 {
    return bits[0]
  }
  let lit = match pool.node(tid) {
    BoolLit(b) => if b { self.const_true } else { self.const_false }
    Var(sort=Bool, ..) => self.fresh_lit()
    Ite(cond~, then_br~, else_br~, ..) =>
      self.mk_ite(
        self.encode_bool(pool, cond),
        self.encode_bool(pool, then_br),
        self.encode_bool(pool, else_br),
      )
    App(op~, args~, ..) =>
      match op {
        Not => -self.encode_bool(pool, args[0])
        And => {
          let mut acc = self.const_true
          for a in args {
            acc = self.mk_and(acc, self.encode_bool(pool, a))
          }
          acc
        }
        Or => {
          let mut acc = self.const_false
          for a in args {
            acc = self.mk_or(acc, self.encode_bool(pool, a))
          }
          acc
        }
        Xor =>
          self.mk_xor(
            self.encode_bool(pool, args[0]),
            self.encode_bool(pool, args[1]),
          )
        Implies =>
          self.mk_or(
            -self.encode_bool(pool, args[0]),
            self.encode_bool(pool, args[1]),
          )
        Eq =>
          if pool.sort_of(args[0]) is BitVec(_) {
            self.mk_eq_bits(
              self.encode_bv(pool, args[0]),
              self.encode_bv(pool, args[1]),
            )
          } else {
            -self.mk_xor(
              self.encode_bool(pool, args[0]),
              self.encode_bool(pool, args[1]),
            )
          }
        BvUlt =>
          self.mk_ult(
            self.encode_bv(pool, args[0]),
            self.encode_bv(pool, args[1]),
          )
        BvUle =>
          -self.mk_ult(
            self.encode_bv(pool, args[1]),
            self.encode_bv(pool, args[0]),
          )
        BvSlt => {
          let xs = self.encode_bv(pool, args[0])
          let ys = self.encode_bv(pool, args[1])
          let msb_x = xs[xs.length() - 1]
          let msb_y = ys[ys.length() - 1]
          let same_sign_ult = self.mk_ult(xs, ys)
          self.mk_ite(self.mk_xor(msb_x, msb_y), msb_x, same_sign_ult)
        }
        BvSle => {
          let xs = self.encode_bv(pool, args[0])
          let ys = self.encode_bv(pool, args[1])
          let msb_x = xs[xs.length() - 1]
          let msb_y = ys[ys.length() - 1]
          let gt = self.mk_ite(
            self.mk_xor(msb_x, msb_y),
            msb_y,
            self.mk_ult(ys, xs),
          )
          -gt
        }
        _ => self.fresh_lit()
      }
    _ => self.fresh_lit()
  }
  self.cache[tid] = [lit]
  lit
}

///|
/// Decode bitvector variable value from a SAT model.
pub fn BvEncoder::decode_bv(
  self : BvEncoder,
  tid : @ir.TermId,
  sat_model : Array[Bool],
) -> (Int32, UInt64)? {
  guard self.cache.get(tid) is Some(bits) else { return None }
  let mut acc = 0UL
  for i = 0; i < bits.length(); i = i + 1 {
    let l = bits[i]
    let bit = if l > 0 { sat_model[l] } else { !sat_model[-l] }
    if bit {
      acc = acc | (1UL << i)
    }
  }
  Some((bits.length(), acc))
}
