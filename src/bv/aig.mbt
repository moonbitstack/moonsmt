///|
fn BvEncoder::fresh_lit(self : BvEncoder) -> Int32 {
  self.sat.new_var()
}

///|
fn BvEncoder::mk_and(self : BvEncoder, a : Int32, b : Int32) -> Int32 {
  if a == self.const_false || b == self.const_false || a == -b {
    return self.const_false
  }
  if a == self.const_true {
    return b
  }
  if b == self.const_true || a == b {
    return a
  }
  let (x, y) = if a < b { (a, b) } else { (b, a) }
  let key = "and:\{x}:\{y}"
  if self.gate_cache.get(key) is Some(z) {
    return z
  }
  let z = self.fresh_lit()
  let _ = self.sat.add_clause_dimacs([-z, x])
  let _ = self.sat.add_clause_dimacs([-z, y])
  let _ = self.sat.add_clause_dimacs([z, -x, -y])
  self.gate_cache[key] = z
  z
}

///|
fn BvEncoder::mk_or(self : BvEncoder, a : Int32, b : Int32) -> Int32 {
  -self.mk_and(-a, -b)
}

///|
fn BvEncoder::mk_xor(self : BvEncoder, a : Int32, b : Int32) -> Int32 {
  if a == self.const_false {
    return b
  }
  if b == self.const_false {
    return a
  }
  if a == self.const_true {
    return -b
  }
  if b == self.const_true {
    return -a
  }
  if a == b {
    return self.const_false
  }
  if a == -b {
    return self.const_true
  }
  let (x, y) = if a < b { (a, b) } else { (b, a) }
  let key = "xor:\{x}:\{y}"
  if self.gate_cache.get(key) is Some(z) {
    return z
  }
  let z = self.fresh_lit()
  let _ = self.sat.add_clause_dimacs([-z, -x, -y])
  let _ = self.sat.add_clause_dimacs([-z, x, y])
  let _ = self.sat.add_clause_dimacs([z, -x, y])
  let _ = self.sat.add_clause_dimacs([z, x, -y])
  self.gate_cache[key] = z
  z
}

///|
fn BvEncoder::mk_ite(
  self : BvEncoder,
  c : Int32,
  t : Int32,
  e : Int32,
) -> Int32 {
  if c == self.const_true {
    return t
  }
  if c == self.const_false {
    return e
  }
  if t == e {
    return t
  }
  let key = "ite:\{c}:\{t}:\{e}"
  if self.gate_cache.get(key) is Some(z) {
    return z
  }
  let z = self.fresh_lit()
  let _ = self.sat.add_clause_dimacs([-c, -t, z])
  let _ = self.sat.add_clause_dimacs([-c, t, -z])
  let _ = self.sat.add_clause_dimacs([c, -e, z])
  let _ = self.sat.add_clause_dimacs([c, e, -z])
  self.gate_cache[key] = z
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
  let mut borrow = self.const_false
  for i = 0; i < xs.length(); i = i + 1 {
    let nxb = self.mk_and(-xs[i], ys[i])
    let eqb = self.mk_and(-self.mk_xor(xs[i], ys[i]), borrow)
    borrow = self.mk_or(nxb, eqb)
  }
  borrow
}

///|
fn BvEncoder::mk_neg(self : BvEncoder, xs : Array[Int32]) -> Array[Int32] {
  let zero = Array::make(xs.length(), self.const_false)
  let inv = xs.map(l => -l)
  self.mk_add(zero, inv, self.const_true)
}

///|
fn BvEncoder::mk_udiv_rem(
  self : BvEncoder,
  num : Array[Int32],
  den : Array[Int32],
) -> (Array[Int32], Array[Int32]) {
  let w = num.length()
  let zero = Array::make(w, self.const_false)
  let ones = Array::make(w, self.const_true)
  let mut rem = zero.copy()
  let quot = Array::make(w, self.const_false)
  for idx = w - 1; idx >= 0; idx = idx - 1 {
    let shifted : Array[Int32] = [num[idx]]
    for j = 0; j < w - 1; j = j + 1 {
      shifted.push(rem[j])
    }
    let ge = -self.mk_ult(shifted, den)
    let neg_den = den.map(l => -l)
    let diff = self.mk_add(shifted, neg_den, self.const_true)
    let next_rem : Array[Int32] = []
    for j = 0; j < w; j = j + 1 {
      next_rem.push(self.mk_ite(ge, diff[j], shifted[j]))
    }
    quot[idx] = ge
    rem = next_rem
  }
  let is_zero = self.mk_eq_bits(den, zero)
  let final_q : Array[Int32] = []
  let final_r : Array[Int32] = []
  for j = 0; j < w; j = j + 1 {
    final_q.push(self.mk_ite(is_zero, ones[j], quot[j]))
    final_r.push(self.mk_ite(is_zero, num[j], rem[j]))
  }
  (final_q, final_r)
}
