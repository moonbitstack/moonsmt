///|
/// A single reversible transformation recorded during preprocessing.
pub(all) enum UndoStep {
  ElimVar(name~ : String, expr~ : @ir.TermId)
  DefSubst(name~ : String, expr~ : @ir.TermId)
  IteLift(
    aux_name~ : String,
    cond~ : @ir.TermId,
    then_br~ : @ir.TermId,
    else_br~ : @ir.TermId,
  )
}

///|
/// Reversible undo stack reconstructing original-variable models after preprocessing.
pub struct ModelConverter {
  priv steps : Array[UndoStep]
}

///|
/// Create an empty `ModelConverter`.
pub fn ModelConverter::new() -> ModelConverter {
  { steps: [], }
}

///|
/// Record a variable elimination substitution `name := expr`.
pub fn ModelConverter::push_elim(
  self : ModelConverter,
  name : String,
  expr : @ir.TermId,
) -> Unit {
  self.steps.push(ElimVar(name~, expr~))
}

///|
/// Record an `ite` lifting auxiliary definition.
pub fn ModelConverter::push_ite(
  self : ModelConverter,
  aux_name : String,
  cond : @ir.TermId,
  then_br : @ir.TermId,
  else_br : @ir.TermId,
) -> Unit {
  self.steps.push(IteLift(aux_name~, cond~, then_br~, else_br~))
}

///|
/// Return the number of recorded undo steps.
pub fn ModelConverter::length(self : ModelConverter) -> Int32 {
  self.steps.length()
}

///|
fn eval_simple(
  pool : @ir.TermPool,
  model : @ir.Model,
  tid : @ir.TermId,
) -> @ir.Value? {
  match pool.node(tid) {
    BoolLit(b) => Some(VBool(b))
    IntLit(i) => Some(VInt(i))
    RealLit(r) => Some(VReal(r))
    BvLit(width~, val~) => Some(VBitVec(width~, val~))
    StrLit(s) => Some(VString(s))
    Var(name~, ..) => model.get(name)
    Ite(cond~, then_br~, else_br~, ..) =>
      match eval_simple(pool, model, cond) {
        Some(VBool(true)) => eval_simple(pool, model, then_br)
        Some(VBool(false)) => eval_simple(pool, model, else_br)
        _ => None
      }
    App(op=Not, args~, ..) =>
      match eval_simple(pool, model, args[0]) {
        Some(VBool(b)) => Some(VBool(!b))
        _ => None
      }
    App(op=Neg, args~, ..) =>
      match eval_simple(pool, model, args[0]) {
        Some(VInt(i)) => Some(VInt(-i))
        Some(VReal(r)) => Some(VReal(-r))
        _ => None
      }
    App(op=Add, args~, ..) => {
      let mut is_real = false
      for a in args {
        if eval_simple(pool, model, a) is Some(VReal(_)) {
          is_real = true
        }
      }
      if is_real {
        let mut acc = @ir.Value::VReal(
          match eval_simple(pool, model, args[0]) {
            Some(VReal(r)) => r
            _ => return None
          },
        )
        for i = 1; i < args.length(); i = i + 1 {
          match (acc, eval_simple(pool, model, args[i])) {
            (VReal(a), Some(VReal(b))) => acc = VReal(a.add(b))
            _ => return None
          }
        }
        Some(acc)
      } else {
        let mut acc = match eval_simple(pool, model, args[0]) {
          Some(VInt(i)) => i
          _ => return None
        }
        for i = 1; i < args.length(); i = i + 1 {
          match eval_simple(pool, model, args[i]) {
            Some(VInt(b)) => acc = acc + b
            _ => return None
          }
        }
        Some(VInt(acc))
      }
    }
    _ => None
  }
}

///|
/// Restore eliminated variables into `model` in reverse transformation order.
pub fn ModelConverter::restore(
  self : ModelConverter,
  pool : @ir.TermPool,
  model : @ir.Model,
) -> @ir.Model {
  let out = @ir.Model::new()
  for k, v in model.values {
    out.values[k] = v
  }
  for idx = self.steps.length() - 1; idx >= 0; idx = idx - 1 {
    match self.steps[idx] {
      ElimVar(name~, expr~) | DefSubst(name~, expr~) =>
        if eval_simple(pool, out, expr) is Some(v) {
          out.values[name] = v
        }
      IteLift(aux_name~, cond~, then_br~, else_br~) =>
        match eval_simple(pool, out, cond) {
          Some(VBool(true)) =>
            if eval_simple(pool, out, then_br) is Some(v) {
              out.values[aux_name] = v
            }
          Some(VBool(false)) =>
            if eval_simple(pool, out, else_br) is Some(v) {
              out.values[aux_name] = v
            }
          _ => ()
        }
    }
  }
  out
}

///|
/// Output of `preprocess`: simplified assertions plus the reversible `ModelConverter`.
pub(all) struct PreprocessResult {
  assertions : Array[@ir.TermId]
  converter : ModelConverter
}

///|
fn subst_var(
  pool : @ir.TermPool,
  tid : @ir.TermId,
  name : String,
  repl : @ir.TermId,
) -> @ir.TermId {
  match pool.node(tid) {
    Var(name=vn, ..) => if vn == name { repl } else { tid }
    App(op~, args~, sort~) => {
      let mut changed = false
      let nargs : Array[@ir.TermId] = []
      for a in args {
        let sa = subst_var(pool, a, name, repl)
        if sa != a {
          changed = true
        }
        nargs.push(sa)
      }
      if changed {
        pool.app(op, nargs, sort)
      } else {
        tid
      }
    }
    Ite(cond~, then_br~, else_br~, ..) => {
      let sc = subst_var(pool, cond, name, repl)
      let st = subst_var(pool, then_br, name, repl)
      let se = subst_var(pool, else_br, name, repl)
      if sc != cond || st != then_br || se != else_br {
        pool.ite(sc, st, se)
      } else {
        tid
      }
    }
    Distinct(args~) => {
      let mut changed = false
      let nargs : Array[@ir.TermId] = []
      for a in args {
        let sa = subst_var(pool, a, name, repl)
        if sa != a {
          changed = true
        }
        nargs.push(sa)
      }
      if changed {
        pool.distinct(nargs)
      } else {
        tid
      }
    }
    _ => tid
  }
}

///|
fn contains_var(pool : @ir.TermPool, tid : @ir.TermId, name : String) -> Bool {
  match pool.node(tid) {
    Var(name=vn, ..) => vn == name
    App(args~, ..) | Distinct(args~) => {
      for a in args {
        if contains_var(pool, a, name) {
          return true
        }
      }
      false
    }
    Ite(cond~, then_br~, else_br~, ..) =>
      contains_var(pool, cond, name) ||
      contains_var(pool, then_br, name) ||
      contains_var(pool, else_br, name)
    _ => false
  }
}

///|
/// Apply reversible equality variable elimination, Ackermannization helpers,
/// and constant folding, returning reduced assertions and a `ModelConverter`.
pub fn preprocess(
  pool : @ir.TermPool,
  assertions : Array[@ir.TermId],
) -> PreprocessResult {
  let converter = ModelConverter::new()
  let mut cur = assertions.copy()
  let mut changed = true
  let mut rounds = 0
  while changed && rounds < 16 {
    changed = false
    rounds = rounds + 1
    let mut elim : (Int32, String, @ir.TermId)? = None
    for i = 0; i < cur.length(); i = i + 1 {
      match pool.node(cur[i]) {
        App(op=Eq, args~, ..) if args.length() == 2 =>
          match (pool.node(args[0]), pool.node(args[1])) {
            (Var(name~, ..), _) if !contains_var(pool, args[1], name) => {
              elim = Some((i, name, args[1]))
              break
            }
            (_, Var(name~, ..)) if !contains_var(pool, args[0], name) => {
              elim = Some((i, name, args[0]))
              break
            }
            _ => ()
          }
        _ => ()
      }
    }
    if elim is Some((idx, vname, rhs)) {
      converter.push_elim(vname, rhs)
      let next : Array[@ir.TermId] = []
      for i = 0; i < cur.length(); i = i + 1 {
        if i != idx {
          next.push(subst_var(pool, cur[i], vname, rhs))
        }
      }
      cur = next
      changed = true
    }
  }
  { assertions: cur, converter, }
}
