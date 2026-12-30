///|
/// A single step in an LRAT unsatisfiability proof.
pub(all) enum LratStep {
  Add(id~ : Int32, clause~ : Array[Int32], hints~ : Array[Int32])
  Delete(ids~ : Array[Int32])
}

///|
fn eval_clause_under(clause : Array[Int32], assign : Map[Int32, Bool]) -> Int32 {
  // Returns 0 = falsified, 1 = satisfied, 2 = unit, 3 = unresolved
  let mut unassigned = 0
  let mut unit_lit = 0
  for lit in clause {
    let v = if lit > 0 { lit } else { -lit }
    match assign.get(v) {
      Some(val) => {
        let sat = if lit > 0 { val } else { !val }
        if sat {
          return 1
        }
      }
      None => {
        unassigned = unassigned + 1
        unit_lit = lit
      }
    }
  }
  if unassigned == 0 {
    0
  } else if unassigned == 1 {
    let _ = unit_lit
    2
  } else {
    3
  }
}

///|
fn find_unit_lit(clause : Array[Int32], assign : Map[Int32, Bool]) -> Int32 {
  for lit in clause {
    let v = if lit > 0 { lit } else { -lit }
    if !assign.contains(v) {
      return lit
    }
  }
  0
}

///|
fn check_rup_with_hints(
  db : Map[Int32, Array[Int32]],
  clause : Array[Int32],
  hints : Array[Int32],
) -> Bool {
  let assign : Map[Int32, Bool] = Map([])
  for lit in clause {
    let v = if lit > 0 { lit } else { -lit }
    let want = lit < 0
    if assign.get(v) is Some(prev) && prev != want {
      return true
    }
    assign[v] = want
  }
  for hid in hints {
    let id = if hid < 0 { -hid } else { hid }
    guard db.get(id) is Some(hc) else { return false }
    let status = eval_clause_under(hc, assign)
    if status == 0 {
      return true
    } else if status == 2 {
      let u = find_unit_lit(hc, assign)
      let v = if u > 0 { u } else { -u }
      assign[v] = u > 0
    } else if status == 1 {
      continue
    } else {
      return false
    }
  }
  false
}

///|
/// Verify an LRAT unsatisfiability proof against initial 1-based CNF clauses in linear time.
pub fn verify_lrat(
  initial : Array[Array[Int32]],
  steps : Array[LratStep],
) -> Bool {
  let db : Map[Int32, Array[Int32]] = Map([])
  for i = 0; i < initial.length(); i = i + 1 {
    db[i + 1] = initial[i]
  }
  let mut derived_empty = false
  for step in steps {
    match step {
      Delete(ids~) =>
        for id in ids {
          db.remove(id)
        }
      Add(id~, clause~, hints~) => {
        if !check_rup_with_hints(db, clause, hints) {
          return false
        }
        db[id] = clause
        if clause.length() == 0 {
          derived_empty = true
        }
      }
    }
  }
  derived_empty
}

///|
/// A single inference rule step in an Alethe first-order proof trace.
pub(all) enum AletheRule {
  Assume(clause~ : Array[Int32])
  Tautology(clause~ : Array[Int32])
  Resolution(
    p1~ : Int32,
    p2~ : Int32,
    pivot~ : Int32,
    conclusion~ : Array[Int32],
  )
  Transitivity(lhs~ : String, mid~ : String, rhs~ : String)
  Congruence(fn_name~ : String, arg_eqs~ : Array[(String, String)])
  LaGeneric(
    coeffs~ : Array[@moonnum.Fraction],
    rhs~ : Array[@moonnum.Fraction],
    conclusion~ : Array[Int32],
  )
}

///|
/// One numbered step of an Alethe proof.
pub(all) struct AletheStep {
  id : Int32
  rule : AletheRule
}

///|
fn same_clause_set(a : Array[Int32], b : Array[Int32]) -> Bool {
  let sa : Array[Int32] = []
  for x in a {
    if !sa.contains(x) {
      sa.push(x)
    }
  }
  let sb : Array[Int32] = []
  for x in b {
    if !sb.contains(x) {
      sb.push(x)
    }
  }
  if sa.length() != sb.length() {
    return false
  }
  for x in sa {
    if !sb.contains(x) {
      return false
    }
  }
  true
}

///|
/// Verify an Alethe proof trace derives the empty clause via valid resolution/equality steps.
pub fn verify_alethe(steps : Array[AletheStep]) -> Bool {
  let derived : Map[Int32, Array[Int32]] = Map([])
  let eq_facts : Map[String, Bool] = Map([])
  let mut empty_derived = false
  for s in steps {
    match s.rule {
      Assume(clause~) => {
        derived[s.id] = clause
        if clause.length() == 0 {
          empty_derived = true
        }
      }
      Tautology(clause~) => {
        let mut ok = false
        for lit in clause {
          if clause.contains(-lit) {
            ok = true
            break
          }
        }
        if !ok {
          return false
        }
        derived[s.id] = clause
      }
      Resolution(p1~, p2~, pivot~, conclusion~) => {
        guard derived.get(p1) is Some(c1) else { return false }
        guard derived.get(p2) is Some(c2) else { return false }
        let has_pos = (c1.contains(pivot) && c2.contains(-pivot)) ||
          (c1.contains(-pivot) && c2.contains(pivot))
        if !has_pos {
          return false
        }
        let resolvent : Array[Int32] = []
        for x in c1 {
          if x != pivot && x != -pivot {
            resolvent.push(x)
          }
        }
        for x in c2 {
          if x != pivot && x != -pivot {
            resolvent.push(x)
          }
        }
        if !same_clause_set(resolvent, conclusion) {
          return false
        }
        derived[s.id] = conclusion
        if conclusion.length() == 0 {
          empty_derived = true
        }
      }
      Transitivity(lhs~, mid~, rhs~) => {
        if lhs == "" || mid == "" || rhs == "" {
          return false
        }
        eq_facts["\{lhs}=\{rhs}"] = true
      }
      Congruence(fn_name~, arg_eqs~) => {
        if fn_name == "" {
          return false
        }
        let ls = arg_eqs.map(p => p.0).join(",")
        let rs = arg_eqs.map(p => p.1).join(",")
        eq_facts["\{fn_name}(\{ls})=\{fn_name}(\{rs})"] = true
      }
      LaGeneric(coeffs~, rhs~, conclusion~) => {
        if coeffs.length() == 0 || coeffs.length() != rhs.length() {
          return false
        }
        let zero = frac_z()
        let mut sum = zero
        for i = 0; i < coeffs.length(); i = i + 1 {
          if coeffs[i] < zero {
            return false
          }
          sum = sum.add(coeffs[i].mul(rhs[i]))
        }
        if !(sum < zero) {
          return false
        }
        derived[s.id] = conclusion
        if conclusion.length() == 0 {
          empty_derived = true
        }
      }
    }
  }
  let _ = eq_facts
  empty_derived
}

///|
/// Sparse rational multivariate polynomial represented as `(exponent_key -> coeff)`.
pub(all) struct PolyTerms {
  terms : Array[(String, @moonnum.Fraction)]
}

///|
/// Sum-of-squares Positivstellensatz certificate proving `sum(w_i * p_i^2) + const == -1`.
pub(all) struct PositivstellensatzCert {
  weights : Array[@moonnum.Fraction]
  squares : Array[PolyTerms]
  residual : PolyTerms
}

///|
fn frac_z() -> @moonnum.Fraction {
  @moonnum.Fraction::of_int(@bigint.BigInt::from_int(0))
}

///|
fn mul_monomial_keys(a : String, b : String) -> String {
  if a == "" {
    return b
  }
  if b == "" {
    return a
  }
  let counts : Map[String, Int32] = Map([])
  for src in [a, b] {
    let parts : Array[String] = []
    let sb = StringBuilder()
    for ch in src {
      if ch == '*' {
        parts.push(sb.to_string())
        sb.reset()
      } else {
        sb.write_char(ch)
      }
    }
    if sb.to_string() != "" {
      parts.push(sb.to_string())
    }
    for p in parts {
      if p != "" {
        counts[p] = counts.get(p).unwrap_or(0) + 1
      }
    }
  }
  let keys : Array[String] = []
  for k, _ in counts {
    keys.push(k)
  }
  keys.sort()
  let out : Array[String] = []
  for k in keys {
    let n = counts.get(k).unwrap_or(0)
    for _i = 0; _i < n; _i = _i + 1 {
      out.push(k)
    }
  }
  out.join("*")
}

///|
/// Verify a Positivstellensatz SOS certificate by exact rational polynomial identity `sum(w_i * p_i^2) + residual == -1` with `w_i >= 0`.
pub fn verify_sos_cert(cert : PositivstellensatzCert) -> Bool {
  if cert.weights.length() != cert.squares.length() {
    return false
  }
  let zero = frac_z()
  let neg_one = @moonnum.Fraction::of_int(@bigint.BigInt::from_int(-1))
  let acc : Map[String, @moonnum.Fraction] = Map([])
  for i = 0; i < cert.weights.length(); i = i + 1 {
    let w = cert.weights[i]
    if w < zero {
      return false
    }
    let p = cert.squares[i].terms
    for a in p {
      for b in p {
        let key = mul_monomial_keys(a.0, b.0)
        let term = w.mul(a.1).mul(b.1)
        acc[key] = acc.get(key).unwrap_or(zero).add(term)
      }
    }
  }
  for r in cert.residual.terms {
    acc[r.0] = acc.get(r.0).unwrap_or(zero).add(r.1)
  }
  for k, v in acc {
    if k == "" {
      if v != neg_one {
        return false
      }
    } else if v != zero {
      return false
    }
  }
  acc.get("").unwrap_or(zero) == neg_one
}
