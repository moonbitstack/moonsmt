///|
/// Regular language AST (`QF_S` / `QF_SLIA` regex terms).
#derive(Eq, @debug.Debug)
pub(all) enum RegLan {
  ReNone
  ReAllChar
  ReAll
  ReStr(String)
  ReRange(Char, Char)
  ReConcat(Array[RegLan])
  ReUnion(Array[RegLan])
  ReStar(RegLan)
  RePlus(RegLan)
  ReOpt(RegLan)
  ReInter(Array[RegLan])
  ReComp(RegLan)
  ReCategory(@moonucd.Category)
}

///|
fn write_class_char(sb : StringBuilder, c : Char) -> Unit {
  match c {
    '\\' | ']' | '[' | '^' | '-' => {
      sb.write_char('\\')
      sb.write_char(c)
    }
    '\n' => sb.write_string("\\n")
    '\r' => sb.write_string("\\r")
    '\t' => sb.write_string("\\t")
    _ => sb.write_char(c)
  }
}

///|
fn write_range_entry(sb : StringBuilder, lo : Char, hi : Char) -> Unit {
  if lo == hi {
    write_class_char(sb, lo)
  } else {
    write_class_char(sb, lo)
    sb.write_char('-')
    write_class_char(sb, hi)
  }
}

///|
/// Compile a `RegLan` expression into a `@moonregex` pattern string.
pub fn RegLan::to_regex_pattern(self : RegLan) -> String {
  match self {
    ReNone => "(?!a)a"
    ReAllChar => "."
    ReAll => ".*"
    ReStr(s) => @moonregex.escape(s)
    ReRange(lo, hi) =>
      if lo > hi {
        "(?!a)a"
      } else {
        let sb = StringBuilder()
        sb.write_char('[')
        write_range_entry(sb, lo, hi)
        sb.write_char(']')
        sb.to_string()
      }
    ReConcat(xs) => {
      let sb = StringBuilder()
      sb.write_string("(?:")
      for x in xs {
        sb.write_string(x.to_regex_pattern())
      }
      sb.write_char(')')
      sb.to_string()
    }
    ReUnion(xs) =>
      if xs.length() == 0 {
        "(?!a)a"
      } else {
        let sb = StringBuilder()
        sb.write_string("(?:")
        for i = 0; i < xs.length(); i = i + 1 {
          if i > 0 {
            sb.write_char('|')
          }
          sb.write_string(xs[i].to_regex_pattern())
        }
        sb.write_char(')')
        sb.to_string()
      }
    ReStar(r) => "(?:\{r.to_regex_pattern()})*"
    RePlus(r) => "(?:\{r.to_regex_pattern()})+"
    ReOpt(r) => "(?:\{r.to_regex_pattern()})?"
    ReInter(_) => ".*"
    ReComp(_) => ".*"
    ReCategory(cat) => {
      let ranges = cat.ranges()
      if ranges.length() == 0 {
        "(?!a)a"
      } else {
        let sb = StringBuilder()
        sb.write_char('[')
        for r in ranges {
          write_range_entry(
            sb,
            Int32::unsafe_to_char(r.0),
            Int32::unsafe_to_char(r.1),
          )
        }
        sb.write_char(']')
        sb.to_string()
      }
    }
  }
}

///|
fn uses_deriv(re : RegLan) -> Bool {
  match re {
    ReInter(_) | ReComp(_) => true
    ReConcat(xs) | ReUnion(xs) => {
      for x in xs {
        if uses_deriv(x) {
          return true
        }
      }
      false
    }
    ReStar(r) | RePlus(r) | ReOpt(r) => uses_deriv(r)
    _ => false
  }
}

///|
/// Match an entire string against a `RegLan` using `@moonregex` (or Brzozowski derivatives for `ReInter`/`ReComp`).
pub fn re_matches(re : RegLan, s : String) -> Bool {
  if uses_deriv(re) {
    re_matches_deriv(re, s)
  } else {
    pattern_matches(re.to_regex_pattern(), s)
  }
}

///|
/// Match an entire string against a pre-compiled `@moonregex` pattern string.
pub fn pattern_matches(pattern : String, s : String) -> Bool {
  (@moonregex.full(
    pattern,
    s,
    flags=@moonregex.Flags::new(dotall=true, unicode=true),
  )
  is Some(_)) catch {
    _ => false
  }
}

///|
/// Return the Unicode general category of `c`.
pub fn unicode_category(c : Char) -> @moonucd.Category {
  @moonucd.category(c)
}

///|
/// Return whether `c` is a Unicode decimal digit.
pub fn is_unicode_digit(c : Char) -> Bool {
  @moonucd.category(c) is Nd
}

///|
/// Exact SMT-LIB v2.6 `str.is_digit` semantics: single ASCII digit `'0'..'9'`.
pub fn is_smt_digit(s : String) -> Bool {
  let chars = s.to_array()
  chars.length() == 1 && chars[0] >= '0' && chars[0] <= '9'
}

///|
/// Exact SMT-LIB v2.6 `str.to_code`: code point of single-char string, or `-1`.
pub fn str_to_code(s : String) -> Int32 {
  let chars = s.to_array()
  if chars.length() == 1 {
    chars[0].to_int()
  } else {
    -1
  }
}

///|
/// Exact SMT-LIB v2.6 `str.from_code`: single-char string for valid scalar in `0..=0x2FFFF` (non-surrogate), else `""`.
pub fn str_from_code(code : Int32) -> String {
  if code < 0 || code > 0x2_FFFF || (code >= 0xD800 && code <= 0xDFFF) {
    ""
  } else {
    Int32::unsafe_to_char(code).to_string()
  }
}

///|
/// Return the Unicode full case fold of a string.
pub fn unicode_case_fold(s : StringView) -> String {
  @moonucd.fold(s)
}

///|
fn sample_strings(re : RegLan, depth~ : Int32 = 0) -> Array[String] {
  if depth > 6 {
    return [""]
  }
  match re {
    ReNone => []
    ReAllChar => ["a", "0", " "]
    ReAll => ["", "a"]
    ReStr(s) => [s]
    ReRange(lo, hi) =>
      if lo > hi {
        []
      } else if lo == hi {
        [lo.to_string()]
      } else {
        [lo.to_string(), hi.to_string()]
      }
    ReConcat(xs) => {
      let mut acc = [""]
      for x in xs {
        let next : Array[String] = []
        let subs = sample_strings(x, depth=depth + 1)
        for p in acc {
          for q in subs {
            if next.length() < 8 {
              next.push(p + q)
            }
          }
        }
        acc = next
      }
      acc
    }
    ReUnion(xs) => {
      let out : Array[String] = []
      for x in xs {
        for s in sample_strings(x, depth=depth + 1) {
          if !out.contains(s) {
            out.push(s)
          }
        }
      }
      out
    }
    ReStar(r) => {
      let out = [""]
      for s in sample_strings(r, depth=depth + 1) {
        if !out.contains(s) {
          out.push(s)
        }
        let two = s + s
        if !out.contains(two) {
          out.push(two)
        }
      }
      out
    }
    RePlus(r) => {
      let out : Array[String] = []
      for s in sample_strings(r, depth=depth + 1) {
        if !out.contains(s) {
          out.push(s)
        }
        let two = s + s
        if !out.contains(two) {
          out.push(two)
        }
      }
      out
    }
    ReOpt(r) => {
      let out = [""]
      for s in sample_strings(r, depth=depth + 1) {
        if !out.contains(s) {
          out.push(s)
        }
      }
      out
    }
    ReInter(xs) => {
      let out : Array[String] = []
      for x in xs {
        for s in sample_strings(x, depth=depth + 1) {
          if re_matches_deriv(re, s) && !out.contains(s) {
            out.push(s)
          }
        }
      }
      out
    }
    ReComp(_) => ["", "a", "b", "0", "1", "aa", "ab"]
    ReCategory(cat) => {
      let ranges = cat.ranges()
      if ranges.length() == 0 {
        []
      } else {
        [Int32::unsafe_to_char(ranges[0].0).to_string()]
      }
    }
  }
}
