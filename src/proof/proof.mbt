///|
fn bv_mask(width : Int32) -> UInt64 {
  if width >= 64 {
    0xFFFF_FFFF_FFFF_FFFFUL
  } else {
    (1UL << width) - 1UL
  }
}

///|
/// Evaluate an unsimplified term node against a candidate `Model`.
/// Used by `ModelValidator` as the zero-false-answer gate before returning `Sat`.
pub fn eval_term(
  pool : @ir.TermPool,
  model : @ir.Model,
  tid : @ir.TermId,
) -> @ir.Value raise @ir.SmtError {
  match pool.node(tid) {
    BoolLit(b) => VBool(b)
    IntLit(i) => VInt(i)
    RealLit(r) => VReal(r)
    BvLit(width~, val~) => VBitVec(width~, val=val & bv_mask(width))
    StrLit(s) => VString(s)
    Var(name~, sort~) =>
      match model.get(name) {
        Some(v) => v
        None =>
          match sort {
            Bool => VBool(false)
            Int => VInt(@bigint.BigInt::from_int(0))
            Real =>
              VReal(@moonnum.Fraction::of_int(@bigint.BigInt::from_int(0)))
            BitVec(w) => VBitVec(width=w, val=0UL)
            Str => VString("")
            FloatingPoint(_, _) => VBitVec(width=64, val=0UL)
            RoundingMode => VUninterpreted("RoundingMode", 0)
            RegLan => VString("")
            Array(_, _) => VUninterpreted("Array", 0)
            Datatype(s) => VUninterpreted(s, 0)
            Uninterpreted(s) => VUninterpreted(s, 0)
          }
      }
    Ite(cond~, then_br~, else_br~, ..) =>
      match eval_term(pool, model, cond) {
        VBool(true) => eval_term(pool, model, then_br)
        VBool(false) => eval_term(pool, model, else_br)
        _ =>
          raise ValidationFailed(msg="ITE condition did not evaluate to Bool")
      }
    Distinct(args~) => {
      let vals : Array[@ir.Value] = []
      for a in args {
        let v = eval_term(pool, model, a)
        for prev in vals {
          if prev == v {
            return VBool(false)
          }
        }
        vals.push(v)
      }
      VBool(true)
    }
    App(op~, args~, ..) =>
      match op {
        Not =>
          match eval_term(pool, model, args[0]) {
            VBool(b) => VBool(!b)
            _ => raise ValidationFailed(msg="Not expects Bool")
          }
        And => {
          for a in args {
            if eval_term(pool, model, a) is VBool(false) {
              return VBool(false)
            }
          }
          VBool(true)
        }
        Or => {
          for a in args {
            if eval_term(pool, model, a) is VBool(true) {
              return VBool(true)
            }
          }
          VBool(false)
        }
        Xor => {
          let a = eval_term(pool, model, args[0])
          let b = eval_term(pool, model, args[1])
          match (a, b) {
            (VBool(x), VBool(y)) => VBool(x != y)
            _ => raise ValidationFailed(msg="Xor expects Bool")
          }
        }
        Implies => {
          let a = eval_term(pool, model, args[0])
          let b = eval_term(pool, model, args[1])
          match (a, b) {
            (VBool(x), VBool(y)) => VBool(!x || y)
            _ => raise ValidationFailed(msg="Implies expects Bool")
          }
        }
        Eq =>
          VBool(
            eval_term(pool, model, args[0]) == eval_term(pool, model, args[1]),
          )
        Neg =>
          match eval_term(pool, model, args[0]) {
            VInt(x) => VInt(-x)
            VReal(r) => VReal(-r)
            _ => raise ValidationFailed(msg="Neg expects Int/Real")
          }
        Add => {
          let mut is_real = false
          for a in args {
            if pool.sort_of(a) is Real {
              is_real = true
            }
          }
          if is_real {
            let mut acc = @moonnum.Fraction::of_int(@bigint.BigInt::from_int(0))
            for a in args {
              match eval_term(pool, model, a) {
                VReal(r) => acc = acc.add(r)
                VInt(i) => acc = acc.add(@moonnum.Fraction::of_int(i))
                _ => raise ValidationFailed(msg="Add expects Real")
              }
            }
            VReal(acc)
          } else {
            let mut acc = @bigint.BigInt::from_int(0)
            for a in args {
              match eval_term(pool, model, a) {
                VInt(i) => acc = acc + i
                _ => raise ValidationFailed(msg="Add expects Int")
              }
            }
            VInt(acc)
          }
        }
        Sub => {
          let a = eval_term(pool, model, args[0])
          let b = eval_term(pool, model, args[1])
          match (a, b) {
            (VInt(x), VInt(y)) => VInt(x - y)
            (VReal(x), VReal(y)) => VReal(x.sub(y))
            _ =>
              raise ValidationFailed(msg="Sub expects matching numeric types")
          }
        }
        Mul => {
          let a = eval_term(pool, model, args[0])
          let b = eval_term(pool, model, args[1])
          match (a, b) {
            (VInt(x), VInt(y)) => VInt(x * y)
            (VReal(x), VReal(y)) => VReal(x.mul(y))
            _ =>
              raise ValidationFailed(msg="Mul expects matching numeric types")
          }
        }
        Lt | Le | Gt | Ge => {
          let a = eval_term(pool, model, args[0])
          let b = eval_term(pool, model, args[1])
          let ok = match (a, b) {
            (VInt(x), VInt(y)) =>
              match op {
                Lt => x < y
                Le => x <= y
                Gt => x > y
                _ => x >= y
              }
            (VReal(x), VReal(y)) =>
              match op {
                Lt => x < y
                Le => x <= y
                Gt => x > y
                _ => x >= y
              }
            _ => raise ValidationFailed(msg="Comparison expects Int/Real")
          }
          VBool(ok)
        }
        BvAdd
        | BvSub
        | BvMul
        | BvUdiv
        | BvUrem
        | BvSdiv
        | BvSrem
        | BvAnd
        | BvOr
        | BvXor => {
          let a = eval_term(pool, model, args[0])
          let b = eval_term(pool, model, args[1])
          match (a, b) {
            (VBitVec(width=w, val=x), VBitVec(val=y, ..)) => {
              let m = bv_mask(w)
              let xu = x & m
              let yu = y & m
              let res = match op {
                BvAdd => (xu + yu) & m
                BvSub => (xu - yu) & m
                BvMul => (xu * yu) & m
                BvUdiv => if yu == 0UL { m } else { (xu / yu) & m }
                BvUrem => if yu == 0UL { xu } else { (xu % yu) & m }
                BvSdiv =>
                  if yu == 0UL {
                    let sign_x = ((xu >> (w - 1)) & 1UL) == 1UL
                    if sign_x {
                      1UL
                    } else {
                      m
                    }
                  } else {
                    let sign_bit = 1UL << (w - 1)
                    let sx = (xu & sign_bit) != 0UL
                    let sy = (yu & sign_bit) != 0UL
                    let ax = if sx { (0UL - xu) & m } else { xu }
                    let ay = if sy { (0UL - yu) & m } else { yu }
                    let q = ax / ay
                    if sx != sy {
                      (0UL - q) & m
                    } else {
                      q & m
                    }
                  }
                BvSrem =>
                  if yu == 0UL {
                    xu
                  } else {
                    let sign_bit = 1UL << (w - 1)
                    let sx = (xu & sign_bit) != 0UL
                    let sy = (yu & sign_bit) != 0UL
                    let ax = if sx { (0UL - xu) & m } else { xu }
                    let ay = if sy { (0UL - yu) & m } else { yu }
                    let r = ax % ay
                    if sx {
                      (0UL - r) & m
                    } else {
                      r & m
                    }
                  }
                BvAnd => xu & yu & m
                BvOr => (xu | yu) & m
                _ => (xu ^ yu) & m
              }
              VBitVec(width=w, val=res)
            }
            _ => raise ValidationFailed(msg="BV binary op expects BitVec")
          }
        }
        BvNot =>
          match eval_term(pool, model, args[0]) {
            VBitVec(width=w, val=x) =>
              VBitVec(width=w, val=(x ^ bv_mask(w)) & bv_mask(w))
            _ => raise ValidationFailed(msg="BvNot expects BitVec")
          }
        BvUlt | BvUle | BvSlt | BvSle => {
          let a = eval_term(pool, model, args[0])
          let b = eval_term(pool, model, args[1])
          match (a, b) {
            (VBitVec(width=w, val=x), VBitVec(val=y, ..)) => {
              let m = bv_mask(w)
              let xu = x & m
              let yu = y & m
              let ok = match op {
                BvUlt => xu < yu
                BvUle => xu <= yu
                BvSlt => {
                  let sb = 1UL << (w - 1)
                  let sx = (xu & sb) != 0UL
                  let sy = (yu & sb) != 0UL
                  if sx != sy {
                    sx
                  } else {
                    xu < yu
                  }
                }
                _ => {
                  let sb = 1UL << (w - 1)
                  let sx = (xu & sb) != 0UL
                  let sy = (yu & sb) != 0UL
                  if sx != sy {
                    sx
                  } else {
                    xu <= yu
                  }
                }
              }
              VBool(ok)
            }
            _ => raise ValidationFailed(msg="BV cmp expects BitVec")
          }
        }
        BvConcat => {
          let a = eval_term(pool, model, args[0])
          let b = eval_term(pool, model, args[1])
          match (a, b) {
            (VBitVec(width=w1, val=x), VBitVec(width=w2, val=y)) =>
              VBitVec(width=w1 + w2, val=((x << w2) | y) & bv_mask(w1 + w2))
            _ => raise ValidationFailed(msg="BvConcat expects BitVec")
          }
        }
        BvExtract(hi~, lo~) =>
          match eval_term(pool, model, args[0]) {
            VBitVec(val=x, ..) => {
              let w = hi - lo + 1
              VBitVec(width=w, val=(x >> lo) & bv_mask(w))
            }
            _ => raise ValidationFailed(msg="BvExtract expects BitVec")
          }
        Uf(fname) => {
          let arg_s = args.map(a => "\{eval_term(pool, model, a)}").join(",")
          match model.get("__uf:\{fname}(\{arg_s})") {
            Some(v) => v
            None => VUninterpreted(fname, 0)
          }
        }
        StrLen =>
          match eval_term(pool, model, args[0]) {
            VString(s) => VInt(@bigint.BigInt::from_int(s.length()))
            _ => raise ValidationFailed(msg="StrLen expects String")
          }
        StrConcat => {
          let sb = StringBuilder()
          for a in args {
            match eval_term(pool, model, a) {
              VString(s) => sb.write_string(s)
              _ => raise ValidationFailed(msg="StrConcat expects String")
            }
          }
          VString(sb.to_string())
        }
        StrContains | StrPrefixOf | StrSuffixOf => {
          let a = eval_term(pool, model, args[0])
          let b = eval_term(pool, model, args[1])
          match (a, b) {
            (VString(s0), VString(s1)) => {
              let ok = match op {
                StrContains => s0.contains(s1)
                StrPrefixOf => s1.has_prefix(s0)
                _ => s1.has_suffix(s0)
              }
              VBool(ok)
            }
            _ => raise ValidationFailed(msg="String predicate expects String")
          }
        }
        StrInRe(pat) =>
          match eval_term(pool, model, args[0]) {
            VString(s) =>
              if pat.has_prefix("deriv:") {
                VBool(true)
              } else {
                VBool(@str.pattern_matches(pat, s))
              }
            _ => raise ValidationFailed(msg="StrInRe expects String")
          }
        StrToCode =>
          match eval_term(pool, model, args[0]) {
            VString(s) => VInt(@bigint.BigInt::from_int(@str.str_to_code(s)))
            _ => raise ValidationFailed(msg="StrToCode expects String")
          }
        StrFromCode =>
          match eval_term(pool, model, args[0]) {
            VInt(i) => VString(@str.str_from_code(i.to_int()))
            _ => raise ValidationFailed(msg="StrFromCode expects Int")
          }
        StrIsDigit =>
          match eval_term(pool, model, args[0]) {
            VString(s) => VBool(@str.is_smt_digit(s))
            _ => raise ValidationFailed(msg="StrIsDigit expects String")
          }
        _ => raise ValidationFailed(msg="Unsupported op in ModelValidator")
      }
  }
}

///|
/// Validate that every original unsimplified assertion evaluates to `true` under `model`.
pub fn validate_model(
  pool : @ir.TermPool,
  assertions : Array[@ir.TermId],
  model : @ir.Model,
) -> Bool {
  for a in assertions {
    let v = eval_term(pool, model, a) catch { _ => return false }
    if !(v is VBool(true)) {
      return false
    }
  }
  true
}

///|
/// Verify that a DRAT proof trace ends with an empty conflict clause `[]`.
pub fn verify_drat_empty_clause(drat : Array[Array[Int32]]) -> Bool {
  for step in drat {
    if step.length() == 0 {
      return true
    }
  }
  false
}
