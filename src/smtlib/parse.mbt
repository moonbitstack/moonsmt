///|
fn parse_sort(sexpr : SExpr) -> @ir.Sort raise @ir.SmtError {
  match sexpr {
    Sym("Bool") => Bool
    Sym("Int") => Int
    Sym("Real") => Real
    Sym("String") => Str
    Sym("RegLan") => RegLan
    Sym("RoundingMode") => RoundingMode
    Sym(name) => Uninterpreted(name)
    List([Sym("_"), Sym("BitVec"), Num(w)]) => BitVec(parse_int_dec(w))
    List([Sym("_"), Sym("FloatingPoint"), Num(eb), Num(sb)]) =>
      FloatingPoint(parse_int_dec(eb), parse_int_dec(sb))
    List([Sym("Array"), k, v]) => Array(parse_sort(k), parse_sort(v))
    _ => raise @ir.InvalidSort(msg="Unsupported sort")
  }
}

///|
fn compile_reglan(sexpr : SExpr) -> @str.RegLan raise @ir.SmtError {
  match sexpr {
    Sym("re.none") => ReNone
    Sym("re.allchar") => ReAllChar
    Sym("re.all") => ReAll
    List([Sym("str.to_re"), StrLit(s)]) => ReStr(s)
    List([Sym("re.range"), StrLit(lo), StrLit(hi)]) => {
      let cs_lo = lo.to_array()
      let cs_hi = hi.to_array()
      if cs_lo.length() != 1 || cs_hi.length() != 1 {
        raise @ir.ParseError(msg="re.range expects single-char bounds")
      }
      ReRange(cs_lo[0], cs_hi[0])
    }
    List([Sym("re.*"), sub]) => ReStar(compile_reglan(sub))
    List([Sym("re.+"), sub]) => RePlus(compile_reglan(sub))
    List([Sym("re.opt"), sub]) => ReOpt(compile_reglan(sub))
    List([Sym("re.comp"), sub]) => ReComp(compile_reglan(sub))
    List(items) if items.length() >= 2 =>
      match items[0] {
        Sym("re.++") => {
          let parts : Array[@str.RegLan] = []
          for i = 1; i < items.length(); i = i + 1 {
            parts.push(compile_reglan(items[i]))
          }
          ReConcat(parts)
        }
        Sym("re.union") => {
          let parts : Array[@str.RegLan] = []
          for i = 1; i < items.length(); i = i + 1 {
            parts.push(compile_reglan(items[i]))
          }
          ReUnion(parts)
        }
        Sym("re.inter") => {
          let parts : Array[@str.RegLan] = []
          for i = 1; i < items.length(); i = i + 1 {
            parts.push(compile_reglan(items[i]))
          }
          ReInter(parts)
        }
        _ => raise @ir.ParseError(msg="Unsupported regex form")
      }
    _ => raise @ir.ParseError(msg="Unsupported regex form")
  }
}

///|
fn SmtContext::compile_sexpr(
  self : SmtContext,
  sexpr : SExpr,
  env : Map[String, @ir.TermId],
) -> @ir.TermId raise @ir.SmtError {
  match sexpr {
    Sym("true") => self.pool.bool_lit(true)
    Sym("false") => self.pool.bool_lit(false)
    Sym(s) => {
      if env.get(s) is Some(t) {
        return t
      }
      if self.vars.get(s) is Some(sort) {
        return self.pool.var_(s, sort)
      }
      if s.has_prefix("#b") {
        let bits = s[2:].to_owned()
        return self.pool.bv_lit(bits.length(), parse_uint64_radix(bits, 2))
      }
      if s.has_prefix("#x") {
        let hex = s[2:].to_owned()
        return self.pool.bv_lit(hex.length() * 4, parse_uint64_radix(hex, 16))
      }
      raise @ir.ParseError(msg="Unknown symbol: \{s}")
    }
    StrLit(s) => self.pool.str_lit(s)
    Num(n) =>
      if n.contains(".") {
        self.pool.real_lit(parse_frac_str(n))
      } else {
        let i = @string.parse_bigint(n) catch {
          _ => raise @ir.ParseError(msg="Bad integer: \{n}")
        }
        self.pool.int_lit(i)
      }
    List(items) => {
      if items.length() == 0 {
        raise @ir.ParseError(msg="Empty S-expression")
      }
      match items[0] {
        List([Sym("_"), Sym("extract"), Num(hi_s), Num(lo_s)]) => {
          let hi = parse_int_dec(hi_s)
          let lo = parse_int_dec(lo_s)
          let arg = self.compile_sexpr(items[1], env)
          return self.pool.app(BvExtract(hi~, lo~), [arg], BitVec(hi - lo + 1))
        }
        Sym("_") =>
          if items.length() == 3 {
            if items[1] is Sym(bv) &&
              bv.has_prefix("bv") &&
              items[2] is Num(w_s) {
              let val = parse_uint64_dec(bv[2:].to_owned())
              let w = parse_int_dec(w_s)
              return self.pool.bv_lit(w, val)
            }
          }
        Sym("let") => {
          guard items.length() == 3 && items[1] is List(bindings) else {
            raise @ir.ParseError(msg="Malformed let")
          }
          let evaluated : Array[(String, @ir.TermId)] = []
          for b in bindings {
            guard b is List([Sym(vname), rhs]) else {
              raise @ir.ParseError(msg="Malformed let binding")
            }
            evaluated.push((vname, self.compile_sexpr(rhs, env)))
          }
          let inner_env : Map[String, @ir.TermId] = Map([])
          for k, v in env {
            inner_env[k] = v
          }
          for pair in evaluated {
            inner_env[pair.0] = pair.1
          }
          return self.compile_sexpr(items[2], inner_env)
        }
        Sym("ite") => {
          let c = self.compile_sexpr(items[1], env)
          let t = self.compile_sexpr(items[2], env)
          let e = self.compile_sexpr(items[3], env)
          return self.pool.ite(c, t, e)
        }
        Sym("distinct") => {
          let args : Array[@ir.TermId] = []
          for i = 1; i < items.length(); i = i + 1 {
            args.push(self.compile_sexpr(items[i], env))
          }
          return self.pool.distinct(args)
        }
        Sym("!") => {
          guard items.length() >= 2 else {
            raise @ir.ParseError(msg="Malformed ! annotation")
          }
          let mut i = 2
          while i + 1 < items.length() {
            if items[i] is Sym(":named") && items[i + 1] is Sym(label) {
              self.last_named_pending = Some(label)
            }
            i = i + 2
          }
          return self.compile_sexpr(items[1], env)
        }
        Sym("str.in_re") => {
          guard items.length() == 3 else {
            raise @ir.ParseError(msg="str.in_re expects 2 arguments")
          }
          let s_term = self.compile_sexpr(items[1], env)
          let re = compile_reglan(items[2])
          let pat = match re {
            ReInter(_) | ReComp(_) => "deriv:\{self.reg_lans.length()}"
            _ => re.to_regex_pattern()
          }
          self.reg_lans[pat] = re
          return self.pool.app(StrInRe(pat), [s_term], Bool)
        }
        Sym(head) => {
          if self.defined_funs.get(head) is Some((params, _ret, body)) {
            let fn_env : Map[String, @ir.TermId] = Map([])
            for k, v in env {
              fn_env[k] = v
            }
            for i = 0; i < params.length(); i = i + 1 {
              fn_env[params[i].0] = self.compile_sexpr(items[i + 1], env)
            }
            return self.compile_sexpr(body, fn_env)
          }
          let args : Array[@ir.TermId] = []
          for i = 1; i < items.length(); i = i + 1 {
            args.push(self.compile_sexpr(items[i], env))
          }
          match head {
            "not" => return self.pool.app(Not, args, Bool)
            "and" => return self.pool.app(And, args, Bool)
            "or" => return self.pool.app(Or, args, Bool)
            "xor" => return self.pool.app(Xor, args, Bool)
            "=>" => return self.pool.app(Implies, args, Bool)
            "=" =>
              return if args.length() == 2 {
                lift_ite_cmp(self.pool, Eq, args[0], args[1])
              } else {
                self.pool.app(Eq, args, Bool)
              }
            "<" => return lift_ite_cmp(self.pool, Lt, args[0], args[1])
            "<=" => return lift_ite_cmp(self.pool, Le, args[0], args[1])
            ">" => return lift_ite_cmp(self.pool, Gt, args[0], args[1])
            ">=" => return lift_ite_cmp(self.pool, Ge, args[0], args[1])
            "+" => return self.pool.app(Add, args, self.pool.sort_of(args[0]))
            "-" =>
              if args.length() == 1 {
                match self.pool.node(args[0]) {
                  IntLit(v) => return self.pool.int_lit(-v)
                  RealLit(r) => return self.pool.real_lit(-r)
                  _ =>
                    return self.pool.app(Neg, args, self.pool.sort_of(args[0]))
                }
              } else {
                let mut cur = args[0]
                let sort = self.pool.sort_of(cur)
                for i = 1; i < args.length(); i = i + 1 {
                  cur = self.pool.app(Sub, [cur, args[i]], sort)
                }
                return cur
              }
            "*" => return self.pool.app(Mul, args, self.pool.sort_of(args[0]))
            "bvnot" =>
              return self.pool.app(BvNot, args, self.pool.sort_of(args[0]))
            "bvand" =>
              return self.pool.app(BvAnd, args, self.pool.sort_of(args[0]))
            "bvor" =>
              return self.pool.app(BvOr, args, self.pool.sort_of(args[0]))
            "bvxor" =>
              return self.pool.app(BvXor, args, self.pool.sort_of(args[0]))
            "bvadd" =>
              return self.pool.app(BvAdd, args, self.pool.sort_of(args[0]))
            "bvsub" =>
              return self.pool.app(BvSub, args, self.pool.sort_of(args[0]))
            "bvmul" =>
              return self.pool.app(BvMul, args, self.pool.sort_of(args[0]))
            "bvudiv" =>
              return self.pool.app(BvUdiv, args, self.pool.sort_of(args[0]))
            "bvurem" =>
              return self.pool.app(BvUrem, args, self.pool.sort_of(args[0]))
            "bvsdiv" =>
              return self.pool.app(BvSdiv, args, self.pool.sort_of(args[0]))
            "bvsrem" =>
              return self.pool.app(BvSrem, args, self.pool.sort_of(args[0]))
            "bvult" => return self.pool.app(BvUlt, args, Bool)
            "bvule" => return self.pool.app(BvUle, args, Bool)
            "bvslt" => return self.pool.app(BvSlt, args, Bool)
            "bvsle" => return self.pool.app(BvSle, args, Bool)
            "concat" =>
              match (self.pool.sort_of(args[0]), self.pool.sort_of(args[1])) {
                (BitVec(w1), BitVec(w2)) =>
                  return self.pool.app(BvConcat, args, BitVec(w1 + w2))
                _ => raise @ir.InvalidSort(msg="concat requires BitVec")
              }
            "str.len" => return self.pool.app(StrLen, args, Int)
            "str.++" => return self.pool.app(StrConcat, args, Str)
            "str.contains" => return self.pool.app(StrContains, args, Bool)
            "str.prefixof" => return self.pool.app(StrPrefixOf, args, Bool)
            "str.suffixof" => return self.pool.app(StrSuffixOf, args, Bool)
            "str.to_code" => return self.pool.app(StrToCode, args, Int)
            "str.from_code" => return self.pool.app(StrFromCode, args, Str)
            "str.is_digit" => return self.pool.app(StrIsDigit, args, Bool)
            _ =>
              if self.funs.get(head) is Some((_, ret_sort)) {
                return self.pool.app(Uf(head), args, ret_sort)
              } else {
                raise @ir.ParseError(msg="Unknown function: \{head}")
              }
          }
        }
        _ => ()
      }
      raise @ir.ParseError(msg="Unsupported S-expression form")
    }
  }
}
