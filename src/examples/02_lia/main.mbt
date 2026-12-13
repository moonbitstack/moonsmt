///|
fn main {
  let out = try! @moonsmt.solve_smt2(
    "(set-logic QF_LIA)(declare-const x Int)(declare-const y Int)(assert (= (+ x y) 10))(assert (>= x 3))(assert (<= y 7))(check-sat)",
  )
  println("moonsmt 02_lia: " + out[0])
}
