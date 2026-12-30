///|
/// Compute a symmetric Pudlák Craig interpolant `I` from a resolution refutation
/// of `A /\ B`. Uses `(I1 \/ p) /\ (I2 \/ ~p)` on shared pivots, `I1 \/ I2` on
/// A-local pivots, and `I1 /\ I2` on B-local pivots.
/// Guarantees `vars(I) subseteq vars(A) cap vars(B)`, `A => I`, and `I /\ B => false`.
pub fn compute_pudlak_interpolant(
  steps : Array[ResStep],
  clauses_a : Array[Array[Int32]],
  clauses_b : Array[Array[Int32]],
) -> InterpFormula? {
  let vars_a = vars_of_clauses(clauses_a)
  let vars_b = vars_of_clauses(clauses_b)
  let table : Map[Int32, InterpFormula] = Map([])
  let mut last_id = -1
  for step in steps {
    match step {
      LeafA(id~, ..) => {
        table[id] = IFalse
        last_id = id
      }
      LeafB(id~, ..) => {
        table[id] = ITrue
        last_id = id
      }
      Resolve(id~, pivot~, left~, right~) => {
        guard (table.get(left), table.get(right)) is (Some(fl), Some(fr)) else {
          return None
        }
        let v = if pivot > 0 { pivot } else { -pivot }
        let in_a = vars_a.contains(v)
        let in_b = vars_b.contains(v)
        table[id] = if in_a && !in_b {
          interp_or(fl, fr)
        } else if !in_a && in_b {
          interp_and(fl, fr)
        } else {
          let p_pos : InterpFormula = if pivot > 0 {
            IVar(v)
          } else {
            INot(IVar(v))
          }
          let p_neg : InterpFormula = if pivot > 0 {
            INot(IVar(v))
          } else {
            IVar(v)
          }
          interp_and(interp_or(fl, p_pos), interp_or(fr, p_neg))
        }
        last_id = id
      }
    }
  }
  if last_id < 0 {
    None
  } else {
    table.get(last_id)
  }
}
