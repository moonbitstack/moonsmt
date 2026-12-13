///|
fn main {
  let out = try! @moonsmt.solve_smt2(
    "(set-logic QF_BV)(declare-const x (_ BitVec 8))(assert (= (bvadd x #x01) #x05))(check-sat)",
  )
  println("moonsmt 01_bv: " + out[0])
}
