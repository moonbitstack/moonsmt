///|
/// Solve a single word equation `lhs == rhs` of string variables and literals
/// using bounded Nielsen prefix-splitting branch search.
pub fn solve_word_eq(
  lhs : Array[String],
  rhs : Array[String],
  literals : Map[String, String],
  max_depth~ : Int32 = 8,
) -> Map[String, String]? {
  let assign : Map[String, String] = Map([])
  for k, v in literals {
    assign[k] = v
  }
  fn expand_side(
    side : Array[String],
    env : Map[String, String],
  ) -> Array[String] {
    let out : Array[String] = []
    for sym in side {
      match env.get(sym) {
        Some(val) =>
          for c in val {
            out.push("#" + c.to_string())
          }
        None => out.push(sym)
      }
    }
    out
  }
  fn go(
    ls : Array[String],
    rs : Array[String],
    env : Map[String, String],
    depth : Int32,
  ) -> Map[String, String]? {
    let l = expand_side(ls, env)
    let r = expand_side(rs, env)
    let mut i = 0
    while i < l.length() && i < r.length() && l[i] == r[i] {
      i = i + 1
    }
    if i == l.length() && i == r.length() {
      return Some(env)
    }
    if i == l.length() || i == r.length() {
      let rem = if i == l.length() { r[i:] } else { l[i:] }
      let next : Map[String, String] = Map([])
      for k, v in env {
        next[k] = v
      }
      for tok in rem {
        if tok.has_prefix("#") {
          return None
        }
        next[tok] = ""
      }
      return Some(next)
    }
    if depth >= max_depth {
      return None
    }
    let a = l[i]
    let b = r[i]
    if a.has_prefix("#") && b.has_prefix("#") {
      return None
    }
    let lrem = l[i:].to_owned()
    let rrem = r[i:].to_owned()
    if !a.has_prefix("#") {
      let e0 : Map[String, String] = Map([])
      for k, v in env {
        e0[k] = v
      }
      e0[a] = ""
      if go(lrem, rrem, e0, depth + 1) is Some(ans) {
        return Some(ans)
      }
      if b.has_prefix("#") {
        let e1 : Map[String, String] = Map([])
        for k, v in env {
          e1[k] = v
        }
        e1[a] = b[1:].to_owned()
        if go(lrem, rrem, e1, depth + 1) is Some(ans) {
          return Some(ans)
        }
      }
    }
    if !b.has_prefix("#") {
      let e0 : Map[String, String] = Map([])
      for k, v in env {
        e0[k] = v
      }
      e0[b] = ""
      if go(lrem, rrem, e0, depth + 1) is Some(ans) {
        return Some(ans)
      }
      if a.has_prefix("#") {
        let e1 : Map[String, String] = Map([])
        for k, v in env {
          e1[k] = v
        }
        e1[b] = a[1:].to_owned()
        if go(lrem, rrem, e1, depth + 1) is Some(ans) {
          return Some(ans)
        }
      }
    }
    None
  }
  go(lhs, rhs, assign, 0)
}

///|
/// Exact SMT-LIB v2.6 `str.indexof` starting at `offset`, returning `-1` if not found.
pub fn str_indexof(s : String, sub : String, offset : Int32) -> Int32 {
  let cs = s.to_array()
  let ts = sub.to_array()
  if offset < 0 || offset > cs.length() {
    return -1
  }
  if ts.length() == 0 {
    return offset
  }
  for i = offset; i + ts.length() <= cs.length(); i = i + 1 {
    let mut ok = true
    for j = 0; j < ts.length(); j = j + 1 {
      if cs[i + j] != ts[j] {
        ok = false
        break
      }
    }
    if ok {
      return i
    }
  }
  -1
}

///|
/// Exact SMT-LIB v2.6 `str.substr(s, start, len)`.
pub fn str_substr(s : String, start : Int32, len : Int32) -> String {
  let cs = s.to_array()
  if start < 0 || len <= 0 || start >= cs.length() {
    return ""
  }
  let end = if start + len < cs.length() { start + len } else { cs.length() }
  let out : Array[Char] = []
  for i = start; i < end; i = i + 1 {
    out.push(cs[i])
  }
  String::from_array(out)
}

///|
/// Exact SMT-LIB v2.6 `str.replace(s, src, dst)` replacing the first occurrence.
pub fn str_replace(s : String, src : String, dst : String) -> String {
  let idx = str_indexof(s, src, 0)
  if idx < 0 {
    return s
  }
  let prefix = str_substr(s, 0, idx)
  let suffix = str_substr(s, idx + src.length(), s.length())
  prefix + dst + suffix
}

///|
/// Exact SMT-LIB v2.6 `str.replace_all(s, src, dst)`.
pub fn str_replace_all(s : String, src : String, dst : String) -> String {
  if src.length() == 0 {
    return s
  }
  let sb = StringBuilder()
  let mut pos = 0
  let slen = s.length()
  while pos <= slen {
    let idx = str_indexof(s, src, pos)
    if idx < 0 {
      sb.write_string(str_substr(s, pos, slen - pos))
      break
    }
    sb.write_string(str_substr(s, pos, idx - pos))
    sb.write_string(dst)
    pos = idx + src.length()
  }
  sb.to_string()
}

///|
/// Exact SMT-LIB v2.6 `str.to_int` (returns `-1` for non-decimal strings).
pub fn str_to_int(s : String) -> Int64 {
  let cs = s.to_array()
  if cs.length() == 0 {
    return -1L
  }
  let mut acc = 0L
  for c in cs {
    if c < '0' || c > '9' {
      return -1L
    }
    acc = acc * 10L + (c.to_int() - '0'.to_int()).to_int64()
  }
  acc
}

///|
/// Exact SMT-LIB v2.6 `str.from_int` (returns `""` for negative integers).
pub fn str_from_int(n : Int64) -> String {
  if n < 0L {
    ""
  } else {
    n.to_string()
  }
}
