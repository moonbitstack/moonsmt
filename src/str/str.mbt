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
/// Return `true` when the regular language accepts the empty string (Brzozowski nullability).
pub fn re_nullable(re : RegLan) -> Bool {
  match re {
    ReNone | ReAllChar | ReRange(_, _) | ReCategory(_) => false
    ReAll | ReStar(_) | ReOpt(_) => true
    ReStr(s) => s.length() == 0
    ReConcat(xs) => {
      for x in xs {
        if !re_nullable(x) {
          return false
        }
      }
      true
    }
    ReUnion(xs) => {
      for x in xs {
        if re_nullable(x) {
          return true
        }
      }
      false
    }
    RePlus(r) => re_nullable(r)
    ReInter(xs) => {
      for x in xs {
        if !re_nullable(x) {
          return false
        }
      }
      true
    }
    ReComp(r) => !re_nullable(r)
  }
}

///|
/// Compute the Brzozowski derivative of `re` with respect to character `c`.
pub fn re_deriv(re : RegLan, c : Char) -> RegLan {
  match re {
    ReNone => ReNone
    ReAllChar => ReStr("")
    ReAll => ReAll
    ReStr(s) => {
      let cs = s.to_array()
      if cs.length() > 0 && cs[0] == c {
        let rest : Array[Char] = []
        for i = 1; i < cs.length(); i = i + 1 {
          rest.push(cs[i])
        }
        ReStr(String::from_array(rest))
      } else {
        ReNone
      }
    }
    ReRange(lo, hi) => if c >= lo && c <= hi { ReStr("") } else { ReNone }
    ReCategory(cat) =>
      if @moonucd.category(c) == cat {
        ReStr("")
      } else {
        ReNone
      }
    ReOpt(r) => re_deriv(r, c)
    ReStar(r) => {
      let dr = re_deriv(r, c)
      if dr is ReNone {
        ReNone
      } else if dr is ReStr("") {
        ReStar(r)
      } else {
        ReConcat([dr, ReStar(r)])
      }
    }
    RePlus(r) => {
      let dr = re_deriv(r, c)
      if dr is ReNone {
        ReNone
      } else if dr is ReStr("") {
        ReStar(r)
      } else {
        ReConcat([dr, ReStar(r)])
      }
    }
    ReUnion(xs) => {
      let ds : Array[RegLan] = []
      for x in xs {
        let dx = re_deriv(x, c)
        if !(dx is ReNone) {
          ds.push(dx)
        }
      }
      if ds.length() == 0 {
        ReNone
      } else if ds.length() == 1 {
        ds[0]
      } else {
        ReUnion(ds)
      }
    }
    ReInter(xs) => {
      let ds : Array[RegLan] = []
      for x in xs {
        let dx = re_deriv(x, c)
        if dx is ReNone {
          return ReNone
        }
        ds.push(dx)
      }
      if ds.length() == 0 {
        ReAll
      } else if ds.length() == 1 {
        ds[0]
      } else {
        ReInter(ds)
      }
    }
    ReComp(r) => ReComp(re_deriv(r, c))
    ReConcat(xs) => {
      if xs.length() == 0 {
        return ReNone
      }
      let head = xs[0]
      let tail : Array[RegLan] = []
      for i = 1; i < xs.length(); i = i + 1 {
        tail.push(xs[i])
      }
      let dhead = re_deriv(head, c)
      let branch1 : RegLan = if dhead is ReNone {
        ReNone
      } else if tail.length() == 0 {
        dhead
      } else if dhead is ReStr("") {
        if tail.length() == 1 {
          tail[0]
        } else {
          ReConcat(tail)
        }
      } else {
        let arr = [dhead]
        for t in tail {
          arr.push(t)
        }
        ReConcat(arr)
      }
      if re_nullable(head) && tail.length() > 0 {
        let rest_re = if tail.length() == 1 { tail[0] } else { ReConcat(tail) }
        let branch2 = re_deriv(rest_re, c)
        match (branch1, branch2) {
          (ReNone, b) => b
          (a, ReNone) => a
          (a, b) => ReUnion([a, b])
        }
      } else {
        branch1
      }
    }
  }
}

///|
/// Match an entire string against a `RegLan` using Brzozowski derivatives (supports `ReInter` and `ReComp`).
pub fn re_matches_deriv(re : RegLan, s : String) -> Bool {
  let mut cur = re
  for c in s {
    cur = re_deriv(cur, c)
    if cur is ReNone {
      return false
    }
  }
  re_nullable(cur)
}

///|
/// Check whether `re` is empty over a bounded sample alphabet via derivative BFS.
pub fn re_is_empty(re : RegLan, alphabet~ : String = "ab01") -> Bool {
  if re_nullable(re) {
    return false
  }
  let queue : Array[RegLan] = [re]
  let mut head = 0
  let mut steps = 0
  while head < queue.length() && steps < 64 {
    let cur = queue[head]
    head = head + 1
    steps = steps + 1
    for c in alphabet {
      let next = re_deriv(cur, c)
      if re_nullable(next) {
        return false
      }
      if !(next is ReNone) && !queue.contains(next) && queue.length() < 64 {
        queue.push(next)
      }
    }
  }
  true
}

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
      // Branch 1: a = ""
      let e0 : Map[String, String] = Map([])
      for k, v in env {
        e0[k] = v
      }
      e0[a] = ""
      if go(lrem, rrem, e0, depth + 1) is Some(ans) {
        return Some(ans)
      }
      // Branch 2: a consumes leading char of b when b is a literal char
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

///|
priv struct StrAtom {
  kind : Int32 // 0=prefix, 1=suffix, 2=contains
  haystack : String
  needle : String
  polarity : Bool
}

///|
priv struct ReConstraint {
  var_name : String
  re : RegLan
  polarity : Bool
}

///|
/// String & regular-language theory solver (`QF_S` / `QF_SLIA`).
pub struct StrSolver {
  priv dsu : @stltree.DisjointSet
  priv var_ids : Map[String, Int32]
  priv var_names : Array[String]
  priv concrete : Map[Int32, String]
  priv disequalities : Array[(String, String)]
  priv concats : Array[(String, Array[String])] // z = parts[0] ++ parts[1] ++ ...
  priv sub_atoms : Array[StrAtom]
  priv re_atoms : Array[ReConstraint]
  priv len_eq : Map[String, Int32]
  priv len_min : Map[String, Int32]
  priv len_max : Map[String, Int32]
}

///|
/// Create an empty string and regular-language solver.
pub fn StrSolver::new() -> StrSolver {
  {
    dsu: @stltree.DisjointSet::new(),
    var_ids: Map([]),
    var_names: [],
    concrete: Map([]),
    disequalities: [],
    concats: [],
    sub_atoms: [],
    re_atoms: [],
    len_eq: Map([]),
    len_min: Map([]),
    len_max: Map([]),
  }
}

///|
fn StrSolver::intern(self : StrSolver, name : String) -> Int32 {
  match self.var_ids.get(name) {
    Some(id) => id
    None => {
      let id = self.dsu.add()
      self.var_ids[name] = id
      self.var_names.push(name)
      id
    }
  }
}

///|
/// Declare a string variable.
pub fn StrSolver::add_var(self : StrSolver, name : String) -> Unit {
  let _ = self.intern(name)
}

///|
/// Assert that variable `name` equals literal `lit`.
pub fn StrSolver::assert_eq_lit(
  self : StrSolver,
  name : String,
  lit : String,
) -> Unit {
  let id = self.intern(name)
  let root = self.dsu.find(id)
  if self.concrete.get(root) is Some(prev) && prev != lit {
    // Preserve conflict by storing mismatch via disequality sentinel.
    self.disequalities.push((name, name))
  } else {
    self.concrete[root] = lit
  }
}

///|
/// Assert equality between two string variables.
pub fn StrSolver::assert_eq_var(
  self : StrSolver,
  a : String,
  b : String,
) -> Unit {
  let ia = self.intern(a)
  let ib = self.intern(b)
  let ra = self.dsu.find(ia)
  let rb = self.dsu.find(ib)
  let ca = self.concrete.get(ra)
  let cb = self.concrete.get(rb)
  let _ = self.dsu.union(ia, ib)
  let r = self.dsu.find(ia)
  match (ca, cb) {
    (Some(va), Some(vb)) =>
      if va != vb {
        self.disequalities.push((a, a))
      } else {
        self.concrete[r] = va
      }
    (Some(va), None) => self.concrete[r] = va
    (None, Some(vb)) => self.concrete[r] = vb
    (None, None) => ()
  }
}

///|
/// Assert disequality between two string variables.
pub fn StrSolver::assert_neq(self : StrSolver, a : String, b : String) -> Unit {
  let _ = self.intern(a)
  let _ = self.intern(b)
  self.disequalities.push((a, b))
}

///|
/// Assert `target == parts[0] ++ parts[1] ++ ...`.
pub fn StrSolver::assert_concat(
  self : StrSolver,
  target : String,
  parts : Array[String],
) -> Unit {
  let _ = self.intern(target)
  for p in parts {
    let _ = self.intern(p)
  }
  self.concats.push((target, parts))
}

///|
/// Assert (or with `polarity=false` negate) that `prefix` is a prefix of `s`.
pub fn StrSolver::assert_prefixof(
  self : StrSolver,
  prefix : String,
  s : String,
  polarity~ : Bool = true,
) -> Unit {
  let _ = self.intern(s)
  self.sub_atoms.push({ kind: 0, haystack: s, needle: prefix, polarity, })
}

///|
/// Assert (or with `polarity=false` negate) that `suffix` is a suffix of `s`.
pub fn StrSolver::assert_suffixof(
  self : StrSolver,
  suffix : String,
  s : String,
  polarity~ : Bool = true,
) -> Unit {
  let _ = self.intern(s)
  self.sub_atoms.push({ kind: 1, haystack: s, needle: suffix, polarity, })
}

///|
/// Assert (or with `polarity=false` negate) that `s` contains `sub`.
pub fn StrSolver::assert_contains(
  self : StrSolver,
  s : String,
  sub : String,
  polarity~ : Bool = true,
) -> Unit {
  let _ = self.intern(s)
  self.sub_atoms.push({ kind: 2, haystack: s, needle: sub, polarity, })
}

///|
/// Assert (or with `polarity=false` negate) that variable `var_name` belongs to `re`.
pub fn StrSolver::assert_in_re(
  self : StrSolver,
  var_name : String,
  re : RegLan,
  polarity~ : Bool = true,
) -> Unit {
  let _ = self.intern(var_name)
  self.re_atoms.push({ var_name, re, polarity, })
}

///|
/// Assert that variable `var_name` has length `len`.
pub fn StrSolver::assert_len_eq(
  self : StrSolver,
  var_name : String,
  len : Int32,
) -> Unit {
  let _ = self.intern(var_name)
  self.len_eq[var_name] = len
}

///|
/// Raise the lower length bound of `var_name` to `len`.
pub fn StrSolver::assert_len_min(
  self : StrSolver,
  var_name : String,
  len : Int32,
) -> Unit {
  let _ = self.intern(var_name)
  let cur = self.len_min.get(var_name).unwrap_or(0)
  if len > cur {
    self.len_min[var_name] = len
  }
}

///|
/// Lower the upper length bound of `var_name` to `len`.
pub fn StrSolver::assert_len_max(
  self : StrSolver,
  var_name : String,
  len : Int32,
) -> Unit {
  let _ = self.intern(var_name)
  match self.len_max.get(var_name) {
    Some(cur) => if len < cur { self.len_max[var_name] = len }
    None => self.len_max[var_name] = len
  }
}

///|
fn StrSolver::val_of(
  self : StrSolver,
  assigned : Map[Int32, String],
  name : String,
) -> String? {
  match self.var_ids.get(name) {
    Some(id) => assigned.get(self.dsu.find(id))
    None => None
  }
}

///|
fn StrSolver::verify_all(self : StrSolver, model : Map[String, String]) -> Bool {
  for pair in self.disequalities {
    let va = model.get(pair.0).unwrap_or("")
    let vb = model.get(pair.1).unwrap_or("")
    if va == vb {
      return false
    }
  }
  for eq in self.concats {
    let target = model.get(eq.0).unwrap_or("")
    let sb = StringBuilder()
    for p in eq.1 {
      sb.write_string(model.get(p).unwrap_or(""))
    }
    if target != sb.to_string() {
      return false
    }
  }
  for a in self.sub_atoms {
    let h = model.get(a.haystack).unwrap_or("")
    let ok = match a.kind {
      0 => h.has_prefix(a.needle)
      1 => h.has_suffix(a.needle)
      _ => h.contains(a.needle)
    }
    if ok != a.polarity {
      return false
    }
  }
  for r in self.re_atoms {
    let v = model.get(r.var_name).unwrap_or("")
    if re_matches(r.re, v) != r.polarity {
      return false
    }
  }
  for k, n in self.len_eq {
    if model.get(k).unwrap_or("").length() != n {
      return false
    }
  }
  for k, n in self.len_min {
    if model.get(k).unwrap_or("").length() < n {
      return false
    }
  }
  for k, n in self.len_max {
    if model.get(k).unwrap_or("").length() > n {
      return false
    }
  }
  true
}

///|
/// Solve string & regular-language constraints, returning concrete assignments on `Sat`.
pub fn StrSolver::check(self : StrSolver) -> Map[String, String]? {
  let assigned : Map[Int32, String] = Map([])
  for k, v in self.concrete {
    assigned[self.dsu.find(k)] = v
  }
  // Fixed-point propagation across concat equations.
  let mut changed = true
  while changed {
    changed = false
    for eq in self.concats {
      let (target, parts) = eq
      let mut all_parts = true
      let sb = StringBuilder()
      for p in parts {
        match self.val_of(assigned, p) {
          Some(s) => sb.write_string(s)
          None => {
            all_parts = false
            break
          }
        }
      }
      let tr = self.dsu.find(self.var_ids.get(target).unwrap())
      if all_parts {
        let joined = sb.to_string()
        match assigned.get(tr) {
          Some(prev) => if prev != joined { return None }
          None => {
            assigned[tr] = joined
            changed = true
          }
        }
      } else if assigned.get(tr) is Some(tval) && parts.length() == 2 {
        let p0 = parts[0]
        let p1 = parts[1]
        match (self.val_of(assigned, p0), self.val_of(assigned, p1)) {
          (Some(v0), None) => {
            if !tval.has_prefix(v0) {
              return None
            }
            let r1 = self.dsu.find(self.var_ids.get(p1).unwrap())
            assigned[r1] = tval[v0.length():].to_owned()
            changed = true
          }
          (None, Some(v1)) => {
            if !tval.has_suffix(v1) {
              return None
            }
            let r0 = self.dsu.find(self.var_ids.get(p0).unwrap())
            assigned[r0] = tval[:tval.length() - v1.length()].to_owned()
            changed = true
          }
          _ => ()
        }
      }
    }
  }

  // Synthesize witnesses for remaining unassigned equivalence classes.
  for i = 0; i < self.var_names.length(); i = i + 1 {
    let name = self.var_names[i]
    let root = self.dsu.find(i)
    if assigned.contains(root) {
      continue
    }
    let cands : Array[String] = ["", "a", "0", "ab"]
    for r in self.re_atoms {
      if self.dsu.find(self.var_ids.get(r.var_name).unwrap()) == root {
        for s in sample_strings(r.re) {
          if !cands.contains(s) {
            cands.push(s)
          }
        }
      }
    }
    for a in self.sub_atoms {
      if self.dsu.find(self.var_ids.get(a.haystack).unwrap()) == root &&
        a.polarity &&
        !cands.contains(a.needle) {
        cands.push(a.needle)
      }
    }
    if self.len_eq.get(name) is Some(n) && n >= 0 {
      cands.insert(0, "a".repeat(n))
    } else if self.len_min.get(name) is Some(n) && n > 0 {
      cands.insert(0, "a".repeat(n))
    }
    let mut picked = ""
    for cand in cands {
      let mut ok = true
      if self.len_eq.get(name) is Some(n) && cand.length() != n {
        ok = false
      }
      if self.len_min.get(name) is Some(n) && cand.length() < n {
        ok = false
      }
      if self.len_max.get(name) is Some(n) && cand.length() > n {
        ok = false
      }
      if ok {
        for r in self.re_atoms {
          if self.dsu.find(self.var_ids.get(r.var_name).unwrap()) == root &&
            re_matches(r.re, cand) != r.polarity {
            ok = false
            break
          }
        }
      }
      if ok {
        for a in self.sub_atoms {
          if self.dsu.find(self.var_ids.get(a.haystack).unwrap()) == root {
            let m = match a.kind {
              0 => cand.has_prefix(a.needle)
              1 => cand.has_suffix(a.needle)
              _ => cand.contains(a.needle)
            }
            if m != a.polarity {
              ok = false
              break
            }
          }
        }
      }
      if ok {
        picked = cand
        break
      }
    }
    assigned[root] = picked
  }

  let model : Map[String, String] = Map([])
  for i = 0; i < self.var_names.length(); i = i + 1 {
    let root = self.dsu.find(i)
    model[self.var_names[i]] = assigned.get(root).unwrap_or("")
  }
  if self.verify_all(model) {
    Some(model)
  } else {
    None
  }
}
