///|
priv enum SExpr {
  Sym(String)
  Num(String)
  StrLit(String)
  List(Array[SExpr])
}

///|
fn is_ws_char(c : Char) -> Bool {
  c == ' ' || c == '\t' || c == '\r' || c == '\n'
}

///|
fn is_atom_char(c : Char) -> Bool {
  !is_ws_char(c) && c != '(' && c != ')' && c != ';' && c != '"' && c != '|'
}

///|
fn smt_ws() -> @moonpsec.Parser[Unit] {
  let space_unit = @moonpsec.take_while1(is_ws_char).map(_ => ())
  let comment_unit = @moonpsec.char(';')
    .then(@moonpsec.take_while(c => c != '\n'))
    .map(_ => ())
  space_unit.or(comment_unit).skip_many()
}

///|
fn is_num_token(tok : String) -> Bool {
  if tok.length() == 0 {
    return false
  }
  let ch0 = tok[0]
  (ch0 >= '0' && ch0 <= '9') ||
  (tok.length() >= 2 && ch0 == '-' && tok[1] >= '0' && tok[1] <= '9')
}

///|
fn smt_sexpr() -> @moonpsec.Parser[SExpr] {
  let ws = smt_ws()
  let quoted = @moonpsec.char('"')
    .then(
      @moonpsec.string("\"\"")
      .attempt()
      .map(_ => '"')
      .or(@moonpsec.satisfy(c => c != '"'))
      .many(),
    )
    .skip(@moonpsec.char('"'))
    .map(cs => StrLit(String::from_array(cs)))
  let pipe_sym = @moonpsec.char('|')
    .then(@moonpsec.take_while(c => c != '|'))
    .skip(@moonpsec.char('|'))
    .map(s => Sym(s))
  let atom = @moonpsec.take_while1(is_atom_char).map(tok => {
    if is_num_token(tok) {
      Num(tok)
    } else {
      Sym(tok)
    }
  })
  @moonpsec.pure(()).and_then(_ => {
    let rec_sexpr = smt_sexpr()
    let list_p = @moonpsec.char('(')
      .then(ws)
      .then(rec_sexpr.skip(ws).many())
      .skip(@moonpsec.char(')'))
      .map(items => List(items))
    list_p.or(quoted).or(pipe_sym).or(atom)
  })
}

///|
fn parse_sexprs(input : StringView) -> Array[SExpr] raise @ir.SmtError {
  let ws = smt_ws()
  let script_p = ws.then(smt_sexpr().skip(ws).many()).eof()
  match @moonpsec.run(script_p, input) {
    Ok(exprs) => exprs
    Err(e) => raise @ir.ParseError(msg=e.to_string())
  }
}

///|
/// Parse a DIMACS CNF problem (`p cnf <nvars> <nclauses>`) using `@moonpsec`.
pub fn parse_dimacs(
  input : StringView,
) -> (Int32, Array[Array[Int32]]) raise @ir.SmtError {
  let space_unit = @moonpsec.take_while1(is_ws_char).map(_ => ())
  let ws_only = space_unit.skip_many()
  let comment_line = @moonpsec.char('c')
    .then(@moonpsec.take_while(c => c != '\n'))
    .map(_ => ())
  let skip_ws = space_unit.or(comment_line).skip_many()
  let int_p = @moonpsec.char('-')
    .optional()
    .and_then(sign => {
      @moonpsec.take_while1(c => c >= '0' && c <= '9').map(digits => {
        let s = match sign {
          Some(_) => "-" + digits
          None => digits
        }
        parse_int_dec(s) catch {
          _ => 0
        }
      })
    })
  let header = skip_ws
    .then(@moonpsec.char('p'))
    .then(ws_only)
    .then(@moonpsec.string("cnf"))
    .then(ws_only)
    .then(int_p)
    .and_then(nvars => ws_only.then(int_p).map(nclauses => (nvars, nclauses)))
  let cnf_p = header.and_then(hdr => {
    skip_ws
    .then(int_p.skip(skip_ws).many())
    .eof()
    .map(nums => (hdr.0, hdr.1, nums))
  })
  match @moonpsec.run(cnf_p, input) {
    Err(e) => raise @ir.ParseError(msg=e.to_string())
    Ok((nvars, _nclauses, nums)) => {
      let clauses : Array[Array[Int32]] = []
      let mut cur : Array[Int32] = []
      for n in nums {
        if n == 0 {
          clauses.push(cur)
          cur = []
        } else {
          cur.push(n)
        }
      }
      if cur.length() > 0 {
        clauses.push(cur)
      }
      (nvars, clauses)
    }
  }
}

///|
fn parse_sort(sexpr : SExpr) -> @ir.Sort raise @ir.SmtError {
  match sexpr {
    Sym("Bool") => Bool
    Sym("Int") => Int
    Sym("Real") => Real
    Sym("String") => Str
    Sym(name) => Uninterpreted(name)
    List([Sym("_"), Sym("BitVec"), Num(w)]) => {
      let width = parse_int_dec(w)
      BitVec(width)
    }
    _ => raise @ir.InvalidSort(msg="Unsupported sort")
  }
}

///|
fn parse_int_dec(s : String) -> Int32 raise @ir.SmtError {
  if s.length() == 0 {
    raise @ir.ParseError(msg="Empty integer")
  }
  let mut neg = false
  let mut idx = 0
  let chars = s.to_array()
  if chars[0] == '-' {
    neg = true
    idx = 1
  }
  if idx >= chars.length() {
    raise @ir.ParseError(msg="Invalid integer: \{s}")
  }
  let mut acc = 0
  for i = idx; i < chars.length(); i = i + 1 {
    let ch = chars[i]
    if ch < '0' || ch > '9' {
      raise @ir.ParseError(msg="Invalid integer: \{s}")
    }
    acc = acc * 10 + (ch.to_int() - '0'.to_int())
  }
  if neg {
    -acc
  } else {
    acc
  }
}

///|
fn parse_int64_dec(s : String) -> Int64 raise @ir.SmtError {
  if s.length() == 0 {
    raise @ir.ParseError(msg="Empty integer")
  }
  let mut neg = false
  let mut idx = 0
  let chars = s.to_array()
  if chars[0] == '-' {
    neg = true
    idx = 1
  }
  if idx >= chars.length() {
    raise @ir.ParseError(msg="Invalid integer: \{s}")
  }
  let mut acc = 0L
  for i = idx; i < chars.length(); i = i + 1 {
    let ch = chars[i]
    if ch < '0' || ch > '9' {
      raise @ir.ParseError(msg="Invalid integer: \{s}")
    }
    acc = acc * 10L + (ch.to_int() - '0'.to_int()).to_int64()
  }
  if neg {
    -acc
  } else {
    acc
  }
}

///|
fn parse_uint64_dec(s : String) -> UInt64 raise @ir.SmtError {
  if s.length() == 0 {
    raise @ir.ParseError(msg="Empty integer")
  }
  let mut acc = 0UL
  for ch in s {
    if ch < '0' || ch > '9' {
      raise @ir.ParseError(msg="Invalid unsigned integer: \{s}")
    }
    acc = acc * 10UL + (ch.to_int() - '0'.to_int()).to_uint64()
  }
  acc
}

///|
fn parse_uint64_radix(s : String, base : Int32) -> UInt64 {
  let mut acc = 0UL
  let b = base.to_uint64()
  for ch in s {
    let d = if ch >= '0' && ch <= '9' {
      (ch.to_int() - '0'.to_int()).to_uint64()
    } else if ch >= 'a' && ch <= 'f' {
      (ch.to_int() - 'a'.to_int() + 10).to_uint64()
    } else if ch >= 'A' && ch <= 'F' {
      (ch.to_int() - 'A'.to_int() + 10).to_uint64()
    } else {
      0UL
    }
    acc = acc * b + d
  }
  acc
}

///|
fn parse_frac_str(s : String) -> @moonnum.Fraction raise @ir.SmtError {
  if s.contains(".") {
    let parts : Array[String] = []
    let sb = StringBuilder()
    for ch in s {
      if ch == '.' {
        parts.push(sb.to_string())
        sb.reset()
      } else {
        sb.write_char(ch)
      }
    }
    parts.push(sb.to_string())
    let int_part = parts[0]
    let dec_part = parts[1]
    let mut den = 1L
    for _i = 0; _i < dec_part.length(); _i = _i + 1 {
      den = den * 10L
    }
    let whole = parse_int64_dec(int_part)
    let frac = if dec_part == "" { 0L } else { parse_int64_dec(dec_part) }
    @moonnum.Fraction::new(
      @bigint.BigInt::from_int64(whole * den + frac),
      @bigint.BigInt::from_int64(den),
    ) catch {
      _ => raise @ir.ParseError(msg="Bad decimal: \{s}")
    }
  } else {
    let v = parse_int64_dec(s)
    @moonnum.Fraction::of_int(@bigint.BigInt::from_int64(v))
  }
}

///|
priv struct Frame {
  assertions_len : Int32
  decls_snapshot : Array[String]
}

///|
/// Stateful DPLL(T) SMT solver context supporting SMT-LIB v2.6 incremental `push`/`pop`,
/// named assertions (`get-unsat-core`), proof trace (`get-proof`), and Nelson-Oppen equality sharing.
pub struct SmtContext {
  pool : @ir.TermPool
  priv vars : Map[String, @ir.Sort]
  priv funs : Map[String, (Array[@ir.Sort], @ir.Sort)]
  priv defined_funs : Map[String, (Array[(String, @ir.Sort)], @ir.Sort, SExpr)]
  priv reg_lans : Map[String, @str.RegLan]
  priv assertions : Array[@ir.TermId]
  priv assert_names : Array[String?]
  priv scopes : Array[Frame]
  priv mut logic : String
  priv mut last_model : @ir.Model?
  priv mut last_core : Array[String]
  priv mut last_proof : String
  priv mut last_named_pending : String?
}

///|
/// Create an empty context with logic `ALL` and no assertions.
pub fn SmtContext::new() -> SmtContext {
  {
    pool: @ir.TermPool::new(),
    vars: Map([]),
    funs: Map([]),
    defined_funs: Map([]),
    reg_lans: Map([]),
    assertions: [],
    assert_names: [],
    scopes: [],
    logic: "ALL",
    last_model: None,
    last_core: [],
    last_proof: "",
    last_named_pending: None,
  }
}

///|
/// Return the active SMT-LIB logic name.
pub fn SmtContext::logic(self : SmtContext) -> String {
  self.logic
}

///|
/// Clear declarations, assertions, scopes, and the cached model.
pub fn SmtContext::reset(self : SmtContext) -> Unit {
  self.vars.clear()
  self.funs.clear()
  self.defined_funs.clear()
  self.assertions.clear()
  self.assert_names.clear()
  self.scopes.clear()
  self.last_model = None
  self.last_core = []
  self.last_proof = ""
  self.last_named_pending = None
}

///|
/// Open an incremental scope that can be restored with `pop`.
pub fn SmtContext::push(self : SmtContext) -> Unit {
  let keys : Array[String] = []
  for k, _ in self.vars {
    keys.push(k)
  }
  self.scopes.push({
    assertions_len: self.assertions.length(),
    decls_snapshot: keys,
  })
}

///|
/// Close `levels` incremental scopes, dropping scoped declarations and assertions.
pub fn SmtContext::pop(self : SmtContext, levels~ : Int32 = 1) -> Unit {
  for _i = 0; _i < levels; _i = _i + 1 {
    guard self.scopes.pop() is Some(f) else { break }
    while self.assertions.length() > f.assertions_len {
      let _ = self.assertions.pop()
      let _ = self.assert_names.pop()
    }
    let keep : Map[String, Bool] = Map([])
    for k in f.decls_snapshot {
      keep[k] = true
    }
    let to_del : Array[String] = []
    for k, _ in self.vars {
      if !keep.contains(k) {
        to_del.push(k)
      }
    }
    for k in to_del {
      self.vars.remove(k)
    }
  }
  self.last_model = None
}

///|
/// Declare a constant of the given sort and return its pooled term.
pub fn SmtContext::declare_const(
  self : SmtContext,
  name : String,
  sort : @ir.Sort,
) -> @ir.TermId {
  self.vars[name] = sort
  self.pool.var_(name, sort)
}

///|
/// Assert a pooled term in the current scope.
pub fn SmtContext::assert_term(self : SmtContext, tid : @ir.TermId) -> Unit {
  self.assertions.push(tid)
  self.assert_names.push(self.last_named_pending)
  self.last_named_pending = None
}

///|
/// Return the names of assertions participating in the most recent unsatisfiable core.
pub fn SmtContext::unsat_core(self : SmtContext) -> Array[String] {
  self.last_core.copy()
}

///|
/// Return the recorded proof trace text from the most recent unsatisfiable check.
pub fn SmtContext::proof_text(self : SmtContext) -> String {
  self.last_proof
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
          // SMT-LIB v2.6 parallel let semantics: evaluate all RHS in outer `env` first.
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
              if args.length() == 2 {
                return lift_ite_cmp(self.pool, Eq, args[0], args[1])
              } else {
                return self.pool.app(Eq, args, Bool)
              }
            "<" => return lift_ite_cmp(self.pool, Lt, args[0], args[1])
            "<=" => return lift_ite_cmp(self.pool, Le, args[0], args[1])
            ">" => return lift_ite_cmp(self.pool, Gt, args[0], args[1])
            ">=" => return lift_ite_cmp(self.pool, Ge, args[0], args[1])
            "+" => {
              let sort = self.pool.sort_of(args[0])
              return self.pool.app(Add, args, sort)
            }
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
            "*" => {
              let sort = self.pool.sort_of(args[0])
              return self.pool.app(Mul, args, sort)
            }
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
            "concat" => {
              let s1 = self.pool.sort_of(args[0])
              let s2 = self.pool.sort_of(args[1])
              match (s1, s2) {
                (BitVec(w1), BitVec(w2)) =>
                  return self.pool.app(BvConcat, args, BitVec(w1 + w2))
                _ => raise @ir.InvalidSort(msg="concat requires BitVec")
              }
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

///|
fn lift_ite_cmp(
  pool : @ir.TermPool,
  op : @ir.Op,
  lhs : @ir.TermId,
  rhs : @ir.TermId,
) -> @ir.TermId {
  match pool.node(lhs) {
    Ite(cond~, then_br~, else_br~, ..) => {
      let t = lift_ite_cmp(pool, op, then_br, rhs)
      let e = lift_ite_cmp(pool, op, else_br, rhs)
      pool.ite(cond, t, e)
    }
    _ =>
      match pool.node(rhs) {
        Ite(cond~, then_br~, else_br~, ..) => {
          let t = lift_ite_cmp(pool, op, lhs, then_br)
          let e = lift_ite_cmp(pool, op, lhs, else_br)
          pool.ite(cond, t, e)
        }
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
    App(op=Mul, args~, ..) => {
      let a0 = pool.node(args[0])
      let a1 = pool.node(args[1])
      match (a0, a1) {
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

///|
fn SmtContext::record_unsat_meta(
  self : SmtContext,
  drat : Array[Array[Int32]],
) -> Unit {
  let core : Array[String] = []
  for name in self.assert_names {
    if name is Some(label) && !core.contains(label) {
      core.push(label)
    }
  }
  self.last_core = core
  let steps = drat.map(c => "(" + c.map(l => l.to_string()).join(" ") + ")")
  if steps.length() > 0 {
    self.last_proof = "(proof " + steps.join(" ") + ")"
  } else {
    self.last_proof = "(proof (unsat))"
  }
}

///|
/// Check satisfiability of all currently asserted formulas using DPLL(T) + mandatory `ModelValidator`.
pub fn SmtContext::check_sat(
  self : SmtContext,
  budget~ : @ir.WorkBudget = @ir.WorkBudget::new(),
) -> @ir.SolverResult {
  self.check_sat_with_budget(@ir.SolverConfig::default(), budget)
}

///|
/// Check satisfiability using a `@moonknob`-merged `SolverConfig`.
pub fn SmtContext::check_sat_with(
  self : SmtContext,
  config : @ir.SolverConfig,
) -> @ir.SolverResult {
  self.check_sat_with_budget(config, config.budget())
}

///|
fn SmtContext::check_sat_with_budget(
  self : SmtContext,
  config : @ir.SolverConfig,
  budget : @ir.WorkBudget,
) -> @ir.SolverResult {
  // Fast path: pure Bool + BitVec goes straight to bit-blasting CDCL.
  let mut all_bv = true
  for a in self.assertions {
    if !is_pure_bv_or_bool(self.pool, a) {
      all_bv = false
      break
    }
  }
  if all_bv {
    let cdcl = @sat.CdclSolver::from_config(config, record_drat=true)
    let bv_enc = @bv.BvEncoder::new(cdcl)
    let bv_vars : Array[(String, Int32, @ir.TermId)] = []
    let bool_vars : Array[(String, Int32)] = []
    for name, sort in self.vars {
      let tid = self.pool.var_(name, sort)
      match sort {
        BitVec(w) => {
          let _ = bv_enc.encode_bv(self.pool, tid)
          bv_vars.push((name, w, tid))
        }
        Bool => {
          let lit = bv_enc.encode_bool(self.pool, tid)
          bool_vars.push((name, lit))
        }
        _ => ()
      }
    }
    for a in self.assertions {
      let lit = bv_enc.encode_bool(self.pool, a)
      if !cdcl.add_clause_dimacs([lit]) {
        return Unsat
      }
    }
    match cdcl.solve(budget~) {
      Unsat => {
        self.record_unsat_meta(cdcl.drat_clauses())
        return Unsat
      }
      Unknown => return Unknown(reason="budget exceeded")
      Sat(bits) => {
        let model = @ir.Model::new()
        for item in bv_vars {
          if bv_enc.decode_bv(item.2, bits) is Some((w, v)) {
            model.values[item.0] = VBitVec(width=w, val=v)
          }
        }
        for item in bool_vars {
          let l = item.1
          let b = if l > 0 { bits[l] } else { !bits[-l] }
          model.values[item.0] = VBool(b)
        }
        if !@proof.validate_model(self.pool, self.assertions, model) {
          return Unknown(reason="ModelValidator rejected candidate model")
        }
        self.last_model = Some(model)
        return Sat(model)
      }
    }
  }

  // General DPLL(T) over Bool skeleton + EUF + LRA + LIA + Str atoms.
  let cdcl = @sat.CdclSolver::from_config(config, record_drat=true)
  let atom_of_lit : Map[Int32, (@ir.TermId, Bool)] = Map([])
  let lit_of_term : Map[@ir.TermId, Int32] = Map([])
  let tseitin_true = cdcl.new_var()
  let _ = cdcl.add_clause_dimacs([tseitin_true])

  fn encode_bool_skel(tid : @ir.TermId) -> Int32 {
    if lit_of_term.get(tid) is Some(l) {
      return l
    }
    let lit = match self.pool.node(tid) {
      BoolLit(b) => if b { tseitin_true } else { -tseitin_true }
      App(op=Not, args~, ..) => -encode_bool_skel(args[0])
      App(op=And, args~, ..) => {
        let z = cdcl.new_var()
        let big : Array[Int32] = [z]
        for a in args {
          let la = encode_bool_skel(a)
          let _ = cdcl.add_clause_dimacs([-z, la])
          big.push(-la)
        }
        let _ = cdcl.add_clause_dimacs(big)
        z
      }
      App(op=Or, args~, ..) => {
        let z = cdcl.new_var()
        let big : Array[Int32] = [-z]
        for a in args {
          let la = encode_bool_skel(a)
          let _ = cdcl.add_clause_dimacs([z, -la])
          big.push(la)
        }
        let _ = cdcl.add_clause_dimacs(big)
        z
      }
      App(op=Implies, args~, ..) => {
        let z = cdcl.new_var()
        let a = encode_bool_skel(args[0])
        let b = encode_bool_skel(args[1])
        let _ = cdcl.add_clause_dimacs([-z, -a, b])
        let _ = cdcl.add_clause_dimacs([z, a])
        let _ = cdcl.add_clause_dimacs([z, -b])
        z
      }
      Ite(cond~, then_br~, else_br~, sort=Bool) => {
        let z = cdcl.new_var()
        let c = encode_bool_skel(cond)
        let t = encode_bool_skel(then_br)
        let e = encode_bool_skel(else_br)
        let _ = cdcl.add_clause_dimacs([-z, -c, t])
        let _ = cdcl.add_clause_dimacs([-z, c, e])
        let _ = cdcl.add_clause_dimacs([z, -c, -t])
        let _ = cdcl.add_clause_dimacs([z, c, -e])
        z
      }
      _ => {
        let v = cdcl.new_var()
        atom_of_lit[v] = (tid, true)
        atom_of_lit[-v] = (tid, false)
        v
      }
    }
    lit_of_term[tid] = lit
    lit
  }

  for a in self.assertions {
    let l = encode_bool_skel(a)
    if !cdcl.add_clause_dimacs([l]) {
      return Unsat
    }
  }

  // Lazy DPLL(T) blocking loop.
  for ;; {
    if !budget.consume() {
      return Unknown(reason="budget exceeded")
    }
    match cdcl.solve(budget~) {
      Unsat => {
        self.record_unsat_meta(cdcl.drat_clauses())
        return Unsat
      }
      Unknown => return Unknown(reason="budget exceeded")
      Sat(bits) => {
        let euf = @euf.EufSolver::new()
        for a in self.assertions {
          euf.register_term(self.pool, a)
        }
        let lra = @lra.LraSolver::new()
        let lia = @lia.LiaSolver::new()
        let str_solver = @str.StrSolver::new()
        let mut has_int = false
        let mut has_real = false
        let mut has_str = false
        for name, sort in self.vars {
          match sort {
            Int => has_int = true
            Real => has_real = true
            Str => {
              has_str = true
              str_solver.add_var(name)
            }
            _ => ()
          }
        }
        let active_lits : Array[Int32] = []
        let model = @ir.Model::new()
        for name, sort in self.vars {
          if sort is Bool {
            let tid = self.pool.var_(name, Bool)
            if lit_of_term.get(tid) is Some(l) {
              let v = if l > 0 { bits[l] } else { !bits[-l] }
              model.values[name] = VBool(v)
            } else {
              model.values[name] = VBool(false)
            }
          }
        }
        let mut atom_conflict = false
        for v = 1; v < bits.length(); v = v + 1 {
          let pos_active = bits[v]
          let key = if pos_active { v } else { -v }
          if atom_of_lit.get(key) is Some((tid, truth)) {
            active_lits.push(key)
            match self.pool.node(tid) {
              Distinct(args~) =>
                if truth {
                  for i = 0; i < args.length(); i = i + 1 {
                    for j = i + 1; j < args.length(); j = j + 1 {
                      euf.assert_neq(args[i], args[j])
                    }
                  }
                }
              App(op=Eq, args~, ..) =>
                if self.pool.sort_of(args[0]) is (Int | Real) {
                  let coeffs : Map[String, @moonnum.Fraction] = Map([])
                  if extract_linear_expr(
                      self.pool,
                      args[0],
                      @moonnum.Fraction::of_int(@bigint.BigInt::from_int(1)),
                      coeffs,
                    )
                    is Some(c0) &&
                    extract_linear_expr(
                      self.pool,
                      args[1],
                      @moonnum.Fraction::of_int(@bigint.BigInt::from_int(-1)),
                      coeffs,
                    )
                    is Some(c1) {
                    let rhs = -c0.add(c1)
                    let terms : Array[(String, @moonnum.Fraction)] = []
                    for k, val in coeffs {
                      terms.push((k, val))
                    }
                    if truth {
                      lra.add_eq(terms, rhs)
                      if has_int {
                        lia.add_eq(
                          terms.map(p => (p.0, p.1.numerator())),
                          rhs.numerator(),
                        )
                      }
                    }
                  }
                } else if self.pool.sort_of(args[0]) is Str {
                  match (self.pool.node(args[0]), self.pool.node(args[1])) {
                    (Var(name=v, ..), StrLit(lit))
                    | (StrLit(lit), Var(name=v, ..)) =>
                      if truth {
                        str_solver.assert_eq_lit(v, lit)
                      } else {
                        let k = "__lit:\{lit}"
                        str_solver.assert_eq_lit(k, lit)
                        str_solver.assert_neq(v, k)
                      }
                    (Var(name=v1, ..), Var(name=v2, ..)) =>
                      if truth {
                        str_solver.assert_eq_var(v1, v2)
                      } else {
                        str_solver.assert_neq(v1, v2)
                      }
                    (Var(name=target, ..), App(op=StrConcat, args=cargs, ..))
                    | (App(op=StrConcat, args=cargs, ..), Var(name=target, ..)) if truth => {
                      let parts : Array[String] = []
                      for ca in cargs {
                        match self.pool.node(ca) {
                          Var(name=pn, ..) => parts.push(pn)
                          StrLit(lit) => {
                            let k = "__lit:\{lit}"
                            str_solver.assert_eq_lit(k, lit)
                            parts.push(k)
                          }
                          _ => ()
                        }
                      }
                      str_solver.assert_concat(target, parts)
                    }
                    _ => ()
                  }
                } else if truth {
                  euf.assert_eq(args[0], args[1])
                } else {
                  euf.assert_neq(args[0], args[1])
                }
              App(op=StrInRe(pat), args~, ..) =>
                if self.pool.node(args[0]) is Var(name=v, ..) {
                  if self.reg_lans.get(pat) is Some(re) {
                    str_solver.assert_in_re(v, re, polarity=truth)
                  }
                }
              App(op=StrPrefixOf, args~, ..) =>
                if self.pool.node(args[0]) is StrLit(p) &&
                  self.pool.node(args[1]) is Var(name=v, ..) {
                  str_solver.assert_prefixof(p, v, polarity=truth)
                }
              App(op=StrSuffixOf, args~, ..) =>
                if self.pool.node(args[0]) is StrLit(suf) &&
                  self.pool.node(args[1]) is Var(name=v, ..) {
                  str_solver.assert_suffixof(suf, v, polarity=truth)
                }
              App(op=StrContains, args~, ..) =>
                if self.pool.node(args[0]) is Var(name=v, ..) &&
                  self.pool.node(args[1]) is StrLit(sub) {
                  str_solver.assert_contains(v, sub, polarity=truth)
                }
              App(op=Lt | Le | Gt | Ge as op, args~, ..) => {
                let coeffs : Map[String, @moonnum.Fraction] = Map([])
                if extract_linear_expr(
                    self.pool,
                    args[0],
                    @moonnum.Fraction::of_int(@bigint.BigInt::from_int(1)),
                    coeffs,
                  )
                  is Some(c0) &&
                  extract_linear_expr(
                    self.pool,
                    args[1],
                    @moonnum.Fraction::of_int(@bigint.BigInt::from_int(-1)),
                    coeffs,
                  )
                  is Some(c1) {
                  let rhs = -c0.add(c1)
                  let terms : Array[(String, @moonnum.Fraction)] = []
                  for k, val in coeffs {
                    terms.push((k, val))
                  }
                  let eff_op = if truth {
                    op
                  } else {
                    match op {
                      Lt => Ge
                      Le => Gt
                      Gt => Le
                      _ => Lt
                    }
                  }
                  let (le_terms, le_rhs, strict) = match eff_op {
                    Le => (terms, rhs, false)
                    Lt => (terms, rhs, true)
                    Ge => (terms.map(p => (p.0, -p.1)), -rhs, false)
                    _ => (terms.map(p => (p.0, -p.1)), -rhs, true)
                  }
                  lra.add_le(le_terms, le_rhs, strict~)
                  if has_int {
                    let iterms = le_terms.map(p => (p.0, p.1.numerator()))
                    let irhs = le_rhs.numerator()
                    if strict {
                      lia.add_lt(iterms, irhs)
                    } else {
                      lia.add_le(iterms, irhs)
                    }
                  }
                }
              }
              _ => ()
            }
          }
        }
        if !euf.check() {
          atom_conflict = true
        }
        if !atom_conflict && has_real {
          match lra.check() {
            Some(sol) =>
              for k, fv in sol {
                model.values[k] = VReal(fv)
              }
            None => atom_conflict = true
          }
        }
        if !atom_conflict && has_int {
          match lia.check() {
            Some(sol) =>
              for k, iv in sol {
                model.values[k] = VInt(iv)
              }
            None => atom_conflict = true
          }
        }
        if !atom_conflict && has_str {
          match str_solver.check() {
            Some(sol) =>
              for k, sv in sol {
                if !k.has_prefix("__lit:") {
                  model.values[k] = VString(sv)
                }
              }
            None => atom_conflict = true
          }
        }
        if atom_conflict {
          let block = active_lits.map(l => -l)
          if block.length() == 0 || !cdcl.add_clause_dimacs(block) {
            self.record_unsat_meta(cdcl.drat_clauses())
            return Unsat
          }
          continue
        }
        // Populate Uninterpreted values from EUF equivalence classes.
        for name, sort in self.vars {
          if sort is Uninterpreted(sname) {
            let tid = self.pool.var_(name, sort)
            model.values[name] = VUninterpreted(sname, euf.rep(tid))
          }
        }
        // Nelson-Oppen equality sharing check: equal arithmetic variables must agree in EUF.
        if !atom_conflict && (has_int || has_real) {
          let arith_vars : Array[(String, @ir.TermId)] = []
          for name, sort in self.vars {
            if sort is (Int | Real) {
              arith_vars.push((name, self.pool.var_(name, sort)))
            }
          }
          let mut shared_changed = true
          while shared_changed {
            shared_changed = false
            for i = 0; i < arith_vars.length(); i = i + 1 {
              for j = i + 1; j < arith_vars.length(); j = j + 1 {
                let (n1, t1) = arith_vars[i]
                let (n2, t2) = arith_vars[j]
                if model.get(n1) == model.get(n2) && euf.rep(t1) != euf.rep(t2) {
                  euf.assert_eq(t1, t2)
                  shared_changed = true
                }
              }
            }
            if shared_changed && !euf.check() {
              atom_conflict = true
              break
            }
          }
          if atom_conflict {
            let block = active_lits.map(l => -l)
            if block.length() == 0 || !cdcl.add_clause_dimacs(block) {
              self.record_unsat_meta(cdcl.drat_clauses())
              return Unsat
            }
            continue
          }
        }
        if !@proof.validate_model(self.pool, self.assertions, model) {
          let block = active_lits.map(l => -l)
          if block.length() == 0 || !cdcl.add_clause_dimacs(block) {
            self.record_unsat_meta(cdcl.drat_clauses())
            return Unsat
          }
          continue
        }
        self.last_model = Some(model)
        return Sat(model)
      }
    }
  }
}

///|
/// Execute an SMT-LIB v2.6 script and return the list of command outputs (`sat`/`unsat`/`unknown`).
pub fn SmtContext::eval_script(
  self : SmtContext,
  script : StringView,
) -> Array[String] raise @ir.SmtError {
  let exprs = parse_sexprs(script)
  let outputs : Array[String] = []
  for cmd in exprs {
    guard cmd is List(items) && items.length() > 0 && items[0] is Sym(op) else {
      raise @ir.ParseError(msg="Expected SMT-LIB command list")
    }
    match op {
      "set-logic" =>
        if items.length() >= 2 && items[1] is Sym(l) {
          self.logic = l
        }
      "set-option" | "set-info" => ()
      "declare-sort" => ()
      "declare-const" => {
        guard items.length() >= 3 && items[1] is Sym(name) else {
          raise @ir.ParseError(msg="Malformed declare-const")
        }
        let sort = parse_sort(items[2])
        let _ = self.declare_const(name, sort)
      }
      "declare-fun" => {
        guard items.length() >= 4 &&
          items[1] is Sym(name) &&
          items[2] is List(ps) else {
          raise @ir.ParseError(msg="Malformed declare-fun")
        }
        let ret = parse_sort(items[3])
        if ps.length() == 0 {
          let _ = self.declare_const(name, ret)
        } else {
          let p_sorts : Array[@ir.Sort] = []
          for p in ps {
            p_sorts.push(parse_sort(p))
          }
          self.funs[name] = (p_sorts, ret)
        }
      }
      "define-fun" => {
        guard items.length() >= 5 &&
          items[1] is Sym(name) &&
          items[2] is List(ps) else {
          raise @ir.ParseError(msg="Malformed define-fun")
        }
        let ret = parse_sort(items[3])
        let params : Array[(String, @ir.Sort)] = []
        for p in ps {
          guard p is List([Sym(pn), psort]) else {
            raise @ir.ParseError(msg="Malformed define-fun param")
          }
          params.push((pn, parse_sort(psort)))
        }
        self.defined_funs[name] = (params, ret, items[4])
      }
      "assert" => {
        guard items.length() >= 2 else {
          raise @ir.ParseError(msg="Malformed assert")
        }
        let t = self.compile_sexpr(items[1], Map([]))
        self.assert_term(t)
      }
      "push" => {
        let n = if items.length() >= 2 && items[1] is Num(ns) {
          parse_int_dec(ns) catch {
            _ => 1
          }
        } else {
          1
        }
        for _i = 0; _i < n; _i = _i + 1 {
          self.push()
        }
      }
      "pop" => {
        let n = if items.length() >= 2 && items[1] is Num(ns) {
          parse_int_dec(ns) catch {
            _ => 1
          }
        } else {
          1
        }
        self.pop(levels=n)
      }
      "check-sat" =>
        match self.check_sat() {
          Sat(_) => outputs.push("sat")
          Unsat => outputs.push("unsat")
          Unknown(_) | @ir.SolverResult::.. => outputs.push("unknown")
        }
      "get-model" =>
        match self.last_model {
          Some(m) => {
            let sb = StringBuilder()
            sb.write_string("(")
            for k, v in m.values {
              sb.write_string("(\{k} \{v}) ")
            }
            sb.write_string(")")
            outputs.push(sb.to_string())
          }
          None => raise @ir.ParseError(msg="No model available")
        }
      "get-unsat-core" => {
        let core = self.last_core.join(" ")
        outputs.push("(\{core})")
      }
      "get-proof" => outputs.push(self.last_proof)
      "reset" => self.reset()
      "exit" => break
      _ => ()
    }
  }
  outputs
}
