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
    (
      "qf_idl_sat", "(set-logic QF_IDL)(declare-const x Int)(declare-const y Int)(assert (<= (- x y) 3))(assert (<= (- y x) -1))(check-sat)",
    ),
    (
      "qf_idl_unsat", "(set-logic QF_IDL)(declare-const x Int)(declare-const y Int)(assert (<= (- x y) 1))(assert (<= (- y x) -2))(check-sat)",
    ),
    (
      "qf_s_sat", "(set-logic QF_S)(declare-const x String)(declare-const y String)(declare-const z String)(assert (= x \"ab\"))(assert (= y \"cd\"))(assert (= z (str.++ x y)))(assert (str.in_re z (re.+ (re.range \"a\" \"z\"))))(check-sat)",
    ),
    (
      "qf_s_unsat", "(set-logic QF_S)(declare-const x String)(assert (= x \"ab1\"))(assert (str.in_re x (re.+ (re.range \"a\" \"z\"))))(check-sat)",
    ),
    (
      "qf_lia_let_define", "(set-logic QF_LIA)(declare-const x Int)(declare-const y Int)(define-fun inc ((v Int)) Int (+ v 1))(assert (= (let ((x 10) (y x)) (+ x y)) 15))(assert (= (inc x) 6))(assert (= y 0))(check-sat)",
    ),
    (
      "qf_uflia_sat", "(set-logic QF_UFLIA)(declare-sort U 0)(declare-fun f (U) U)(declare-const a U)(declare-const b U)(declare-const x Int)(declare-const y Int)(assert (= x 3))(assert (= y 3))(assert (= a b))(assert (= (f a) (f b)))(check-sat)",
    ),
    (
      "qf_bv_udiv_sat", "(set-logic QF_BV)(declare-const x (_ BitVec 8))(assert (= (bvudiv x #x02) #x04))(check-sat)",
    ),
    (
      "qf_bv_sdiv_unsat", "(set-logic QF_BV)(declare-const x (_ BitVec 8))(assert (= x #x06))(assert (= (bvsdiv x #x02) #x04))(check-sat)",
    ),
    (
      "qf_s_re_inter_sat", "(set-logic QF_S)(declare-const x String)(assert (= x \"ab\"))(assert (str.in_re x (re.inter (re.+ (re.range \"a\" \"z\")) (re.comp (str.to_re \"cd\")))))(check-sat)",
    ),
  ]
  for item in cases {
    let (name, script) = item
    let out = @moonsmt.solve_smt2(script) catch { e => ["error: \{e}"] }
    let verdict = if out.length() > 0 { out[0] } else { "empty" }
    println("\{name}\t\{verdict}\t\{script}")
  }
}
