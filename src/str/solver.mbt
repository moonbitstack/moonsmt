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
struct StrSolver {
  dsu : @stltree.DisjointSet
  var_ids : Map[String, Int32]
  var_names : Array[String]
  concrete : Map[Int32, String]
  disequalities : Array[(String, String)]
  concats : Array[(String, Array[String])]
  sub_atoms : Array[StrAtom]
  re_atoms : Array[ReConstraint]
  len_eq : Map[String, Int32]
  len_min : Map[String, Int32]
  len_max : Map[String, Int32]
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
  let ca = self.concrete.get(self.dsu.find(ia))
  let cb = self.concrete.get(self.dsu.find(ib))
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
    if model.get(pair.0).unwrap_or("") == model.get(pair.1).unwrap_or("") {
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
    if re_matches(r.re, model.get(r.var_name).unwrap_or("")) != r.polarity {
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
        match
          (self.val_of(assigned, parts[0]), self.val_of(assigned, parts[1])) {
          (Some(v0), None) => {
            if !tval.has_prefix(v0) {
              return None
            }
            assigned[self.dsu.find(self.var_ids.get(parts[1]).unwrap())] = tval[v0.length():].to_owned()
            changed = true
          }
          (None, Some(v1)) => {
            if !tval.has_suffix(v1) {
              return None
            }
            assigned[self.dsu.find(self.var_ids.get(parts[0]).unwrap())] = tval[:tval.length() -
            v1.length()].to_owned()
            changed = true
          }
          _ => ()
        }
      }
    }
  }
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
    model[self.var_names[i]] = assigned.get(self.dsu.find(i)).unwrap_or("")
  }
  if self.verify_all(model) {
    Some(model)
  } else {
    None
  }
}
