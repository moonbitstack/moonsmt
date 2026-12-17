// Input scripts for the live proof desk. Only the SMT-LIB text lives here;
// every verdict, model and transcript is produced by the compiled engine.
export const SAMPLES = {
  lia: {
    label: "QF_LIA · witness",
    script: `(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (>= x 2))
(assert (>= y 1))
(assert (<= (+ x y) 5))
(check-sat)
(get-model)`,
  },
  lra: {
    label: "QF_LRA · strict cycle",
    script: `(set-logic QF_LRA)
(declare-const a Real)
(declare-const b Real)
(assert (< a b))
(assert (< b a))
(check-sat)`,
  },
  uf: {
    label: "QF_UF · congruence",
    script: `(set-logic QF_UF)
(declare-sort U 0)
(declare-fun f (U) U)
(declare-const a U)
(declare-const b U)
(assert (= a b))
(assert (not (= (f a) (f b))))
(check-sat)`,
  },
  bv: {
    label: "QF_BV · byte sum",
    script: `(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(declare-const y (_ BitVec 8))
(assert (= (bvadd x y) #x0a))
(assert (= x #x03))
(check-sat)
(get-model)`,
  },
  str: {
    label: "QF_S · contains",
    script: `(set-logic QF_S)
(declare-const s String)
(assert (= s "moonsmt"))
(assert (str.contains s "smt"))
(check-sat)
(get-model)`,
  },
  inc: {
    label: "QF_LIA · push/pop",
    script: `(set-logic QF_LIA)
(declare-const x Int)
(assert (>= x 1))
(check-sat)
(push 1)
(assert (<= x 0))
(check-sat)
(pop 1)
(check-sat)`,
  },
  edge: {
    label: "QF_LIA · tight interval",
    script: `(set-logic QF_LIA)
(declare-const x Int)
(assert (> x 2))
(assert (< x 4))
(check-sat)
(get-model)`,
  },
};
