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
/// Parse a weighted partial MaxSAT WCNF file (`h`/`<weight> lits... 0` or `p wcnf ...`).
/// Returns `(hard_clauses, soft_clauses)` where each soft clause is `(weight, lits)`.
pub fn parse_wcnf(
  input : StringView,
) -> (Array[Array[Int32]], Array[(Int64, Array[Int32])]) raise @ir.SmtError {
  let hard : Array[Array[Int32]] = []
  let soft : Array[(Int64, Array[Int32])] = []
  let mut top_weight : Int64? = None
  for raw in input.to_owned().split("\n") {
    let line = raw.trim().to_owned()
    if line.length() == 0 || line.has_prefix("c") {
      continue
    }
    let toks : Array[String] = []
    for part in line.split(" ") {
      let t = part.trim().to_owned()
      if t.length() > 0 {
        toks.push(t)
      }
    }
    if toks.length() == 0 {
      continue
    }
    if toks[0] == "p" {
      if toks.length() >= 5 && toks[1] == "wcnf" {
        top_weight = Some(parse_int64_dec(toks[4]))
      }
      continue
    }
    let is_hard_tag = toks[0] == "h"
    let lits : Array[Int32] = []
    for i = 1; i < toks.length(); i = i + 1 {
      let l = parse_int_dec(toks[i])
      if l == 0 {
        break
      }
      lits.push(l)
    }
    if is_hard_tag {
      hard.push(lits)
    } else {
      let w = parse_int64_dec(toks[0])
      match top_weight {
        Some(top) if w >= top => hard.push(lits)
        _ => soft.push((w, lits))
      }
    }
  }
  (hard, soft)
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
