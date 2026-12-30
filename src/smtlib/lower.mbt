///|
fn lift_ite_cmp(
  pool : @ir.TermPool,
  op : @ir.Op,
  lhs : @ir.TermId,
  rhs : @ir.TermId,
) -> @ir.TermId {
  match pool.node(lhs) {
    Ite(cond~, then_br~, else_br~, ..) =>
      pool.ite(
        cond,
        lift_ite_cmp(pool, op, then_br, rhs),
        lift_ite_cmp(pool, op, else_br, rhs),
      )
    _ =>
      match pool.node(rhs) {
        Ite(cond~, then_br~, else_br~, ..) =>
          pool.ite(
            cond,
            lift_ite_cmp(pool, op, lhs, then_br),
            lift_ite_cmp(pool, op, lhs, else_br),
          )
        _ => pool.app(op, [lhs, rhs], Bool)
      }
  }
}

///|
fn extract_linear_expr(
  pool : @ir.TermPool,
  tid : @ir.TermId,
  scale : @moonnum.Fraction,
  out : Map[String, @moonnum.Fraction],
) -> @moonnum.Fraction? {
  match pool.node(tid) {
    IntLit(i) => Some(scale.mul(@moonnum.Fraction::of_int(i)))
    RealLit(r) => Some(scale.mul(r))
    Var(name~, ..) => {
      let prev = out
        .get(name)
        .unwrap_or(@moonnum.Fraction::of_int(@bigint.BigInt::from_int(0)))
      out[name] = prev.add(scale)
      Some(@moonnum.Fraction::of_int(@bigint.BigInt::from_int(0)))
    }
    App(op=Neg, args~, ..) => extract_linear_expr(pool, args[0], -scale, out)
    App(op=Add, args~, ..) => {
      let mut cst = @moonnum.Fraction::of_int(@bigint.BigInt::from_int(0))
      for a in args {
        guard extract_linear_expr(pool, a, scale, out) is Some(c) else {
          return None
        }
        cst = cst.add(c)
      }
      Some(cst)
    }
    App(op=Sub, args~, ..) => {
      guard extract_linear_expr(pool, args[0], scale, out) is Some(c1) else {
        return None
      }
      guard extract_linear_expr(pool, args[1], -scale, out) is Some(c2) else {
        return None
      }
      Some(c1.add(c2))
    }
    App(op=Mul, args~, ..) =>
      match (pool.node(args[0]), pool.node(args[1])) {
        (IntLit(k), _) =>
          extract_linear_expr(
            pool,
            args[1],
            scale.mul(@moonnum.Fraction::of_int(k)),
            out,
          )
        (RealLit(k), _) => extract_linear_expr(pool, args[1], scale.mul(k), out)
        (_, IntLit(k)) =>
          extract_linear_expr(
            pool,
            args[0],
            scale.mul(@moonnum.Fraction::of_int(k)),
            out,
          )
        (_, RealLit(k)) => extract_linear_expr(pool, args[0], scale.mul(k), out)
        _ => None
      }
    _ => None
  }
}

///|
fn is_pure_bv_or_bool(pool : @ir.TermPool, tid : @ir.TermId) -> Bool {
  match pool.node(tid) {
    BoolLit(_) | BvLit(_, ..) => true
    Var(sort=Bool | BitVec(_), ..) => true
    Ite(cond~, then_br~, else_br~, ..) =>
      is_pure_bv_or_bool(pool, cond) &&
      is_pure_bv_or_bool(pool, then_br) &&
      is_pure_bv_or_bool(pool, else_br)
    App(op~, args~, ..) =>
      match op {
        Not
        | And
        | Or
        | Xor
        | Implies
        | Eq
        | BvNot
        | BvAnd
        | BvOr
        | BvXor
        | BvAdd
        | BvSub
        | BvMul
        | BvUdiv
        | BvUrem
        | BvSdiv
        | BvSrem
        | BvUlt
        | BvUle
        | BvSlt
        | BvSle
        | BvConcat
        | BvExtract(_, ..) => {
          for a in args {
            if !is_pure_bv_or_bool(pool, a) {
              return false
            }
          }
          true
        }
        _ => false
      }
    _ => false
  }
}
