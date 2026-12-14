///|
fn main {
  let cases : Array[(String, String)] = [
    (
      "qf_uf_sat", "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (U) U)(declare-const a U)(declare-const b U)(assert (= a b))(assert (= (f a) (f b)))(check-sat)",
    ),
    (
      "qf_uf_unsat", "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (U) U)(declare-const a U)(declare-const b U)(assert (= a b))(assert (not (= (f a) (f b))))(check-sat)",
    ),
    (
      "qf_lra_sat", "(set-logic QF_LRA)(declare-const x Real)(declare-const y Real)(assert (>= (+ x y) 3.0))(assert (<= x 2.0))(assert (<= y 2.0))(check-sat)",
    ),
    (
      "qf_lra_unsat", "(set-logic QF_LRA)(declare-const x Real)(assert (> x 5.0))(assert (< x 4.0))(check-sat)",
    ),
    (
      "qf_lia_sat", "(set-logic QF_LIA)(declare-const x Int)(declare-const y Int)(assert (= (+ x y) 7))(assert (>= x 3))(assert (>= y 2))(check-sat)",
    ),
    (
      "qf_lia_unsat", "(set-logic QF_LIA)(declare-const x Int)(assert (>= x 4))(assert (<= x 3))(check-sat)",
    ),
    (
      "qf_bv_sat", "(set-logic QF_BV)(declare-const x (_ BitVec 8))(assert (= (bvadd x #x01) #x05))(check-sat)",
    ),
    (
      "qf_bv_unsat", "(set-logic QF_BV)(declare-const x (_ BitVec 8))(assert (= (bvadd x #x01) x))(check-sat)",
    ),
  ]
  for item in cases {
    let (name, script) = item
    let out = @moonsmt.solve_smt2(script) catch { e => ["error: \{e}"] }
    let verdict = if out.length() > 0 { out[0] } else { "empty" }
    println("\{name}\t\{verdict}\t\{script}")
  }
}
