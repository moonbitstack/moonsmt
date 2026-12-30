///|
/// Format an `@ir.Sort` in canonical SMT-LIB v2.6 syntax.
pub fn print_sort(sort : @ir.Sort) -> String {
  match sort {
    Bool => "Bool"
    Int => "Int"
    Real => "Real"
    BitVec(w) => "(_ BitVec \{w})"
    FloatingPoint(eb, sb) => "(_ FloatingPoint \{eb} \{sb})"
    RoundingMode => "RoundingMode"
    Str => "String"
    RegLan => "RegLan"
    Array(k, v) => "(Array \{print_sort(k)} \{print_sort(v)})"
    Datatype(name) => name
    Uninterpreted(name) => name
  }
}

///|
/// Format a concrete `@ir.Value` in canonical SMT-LIB v2.6 syntax.
pub fn print_value(val : @ir.Value) -> String {
  match val {
    VBool(b) => b.to_string()
    VInt(i) =>
      if i < @bigint.BigInt::from_int(0) {
        "(- \{-i})"
      } else {
        i.to_string()
      }
    VReal(r) =>
      if r.is_integer() {
        "\{r.numerator()}.0"
      } else {
        "(/ \{r.numerator()} \{r.denominator()})"
      }
    VBitVec(width~, val~) => "(_ bv\{val} \{width})"
    VString(s) => "\"\{s}\""
    VUninterpreted(s, id) => "\{s}!\{id}"
  }
}

///|
fn print_op(op : @ir.Op) -> String {
  match op {
    Not => "not"
    And => "and"
    Or => "or"
    Xor => "xor"
    Implies => "=>"
    Eq => "="
    Add => "+"
    Sub => "-"
    Mul => "*"
    Div => "div"
    Mod => "mod"
    Neg => "-"
    Lt => "<"
    Le => "<="
    Gt => ">"
    Ge => ">="
    BvAdd => "bvadd"
    BvSub => "bvsub"
    BvMul => "bvmul"
    BvUdiv => "bvudiv"
    BvUrem => "bvurem"
    BvSdiv => "bvsdiv"
    BvSrem => "bvsrem"
    BvAnd => "bvand"
    BvOr => "bvor"
    BvXor => "bvxor"
    BvNot => "bvnot"
    BvShl => "bvshl"
    BvLshr => "bvlshr"
    BvAshr => "bvashr"
    BvUlt => "bvult"
    BvUle => "bvule"
    BvSlt => "bvslt"
    BvSle => "bvsle"
    BvConcat => "concat"
    BvExtract(hi~, lo~) => "(_ extract \{hi} \{lo})"
    StrLen => "str.len"
    StrConcat => "str.++"
    StrContains => "str.contains"
    StrPrefixOf => "str.prefixof"
    StrSuffixOf => "str.suffixof"
    StrInRe(_) => "str.in_re"
    StrToCode => "str.to_code"
    StrFromCode => "str.from_code"
    StrIsDigit => "str.is_digit"
    Uf(name) => name
  }
}

///|
/// Format a pooled term DAG node in canonical SMT-LIB v2.6 syntax.
pub fn print_term(pool : @ir.TermPool, tid : @ir.TermId) -> String {
  match pool.node(tid) {
    BoolLit(b) => b.to_string()
    IntLit(i) =>
      if i < @bigint.BigInt::from_int(0) {
        "(- \{-i})"
      } else {
        i.to_string()
      }
    RealLit(r) =>
      if r.is_integer() {
        "\{r.numerator()}.0"
      } else {
        "(/ \{r.numerator()} \{r.denominator()})"
      }
    BvLit(width~, val~) => "(_ bv\{val} \{width})"
    StrLit(s) => "\"\{s}\""
    Var(name~, ..) => name
    App(op~, args~, ..) => {
      let head = print_op(op)
      if args.length() == 0 {
        head
      } else {
        let rendered = args.map(a => print_term(pool, a)).join(" ")
        "(\{head} \{rendered})"
      }
    }
    Ite(cond~, then_br~, else_br~, ..) =>
      "(ite \{print_term(pool, cond)} \{print_term(pool, then_br)} \{print_term(pool, else_br)})"
    Distinct(args~) => {
      let rendered = args.map(a => print_term(pool, a)).join(" ")
      "(distinct \{rendered})"
    }
  }
}

///|
/// Format a `@ir.Model` as an SMT-LIB v2.6 `get-model` response string.
pub fn print_model(model : @ir.Model) -> String {
  let sb = StringBuilder()
  sb.write_string("(")
  for k, v in model.values {
    sb.write_string("(\{k} \{v}) ")
  }
  sb.write_string(")")
  sb.to_string()
}

///|
/// Format a list of asserted terms as a canonical SMT-LIB v2.6 script ending with `(check-sat)`.
pub fn print_script(
  pool : @ir.TermPool,
  assertions : Array[@ir.TermId],
) -> String {
  let sb = StringBuilder()
  for a in assertions {
    sb.write_string("(assert ")
    sb.write_string(print_term(pool, a))
    sb.write_string(")\n")
  }
  sb.write_string("(check-sat)\n")
  sb.to_string()
}
