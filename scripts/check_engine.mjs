// Node smoke check for the browser engine compiled from src/examples/browser.
// Run after copying the build to docs/engine/moonsmt.js:
//   node scripts/check_engine.mjs
import { certificates, solve_smt2 } from "../docs/engine/moonsmt.js";

const cases = [
  {
    name: "QF_LIA sat witness",
    script: `(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (>= x 2))
(assert (>= y 1))
(assert (<= (+ x y) 5))
(check-sat)
(get-model)`,
    verdict: "sat",
    modelHas: ["x 2", "y 1"],
  },
  {
    name: "QF_LIA unsat",
    script: `(set-logic QF_LIA)
(declare-const x Int)
(assert (> x 10))
(assert (< x 3))
(check-sat)`,
    verdict: "unsat",
  },
  {
    name: "QF_LRA strict cycle",
    script: `(set-logic QF_LRA)
(declare-const a Real)
(declare-const b Real)
(assert (< a b))
(assert (< b a))
(check-sat)`,
    verdict: "unsat",
  },
  {
    name: "QF_UF congruence clash",
    script: `(set-logic QF_UF)
(declare-sort U 0)
(declare-fun f (U) U)
(declare-const a U)
(declare-const b U)
(assert (= a b))
(assert (not (= (f a) (f b))))
(check-sat)`,
    verdict: "unsat",
  },
  {
    name: "QF_BV byte sum",
    script: `(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(declare-const y (_ BitVec 8))
(assert (= (bvadd x y) #x0a))
(assert (= x #x03))
(check-sat)
(get-model)`,
    verdict: "sat",
    modelHas: ["x bv(3, 8)", "y bv(7, 8)"],
  },
  {
    name: "QF_S contains",
    script: `(set-logic QF_S)
(declare-const s String)
(assert (= s "moonsmt"))
(assert (str.contains s "smt"))
(check-sat)
(get-model)`,
    verdict: "sat",
    modelHas: ['s "moonsmt"'],
  },
  {
    name: "incremental push/pop",
    script: `(set-logic QF_LIA)
(declare-const x Int)
(assert (>= x 1))
(check-sat)
(push 1)
(assert (<= x 0))
(check-sat)
(pop 1)
(check-sat)`,
    verdict: "sat",
    outputs: ["sat", "unsat", "sat"],
  },
  {
    name: "parse error is reported",
    script: `(set-logic QF_LIA)
(assert (> x 1))
(check-sat)`,
    verdict: "error",
    errorHas: "ParseError",
  },
];

let failed = 0;
for (const item of cases) {
  const raw = solve_smt2(item.script);
  let report;
  try {
    report = JSON.parse(raw);
  } catch (error) {
    console.log(`FAIL ${item.name}: non-JSON response ${raw.slice(0, 120)}`);
    failed += 1;
    continue;
  }
  const problems = [];
  if (report.verdict !== item.verdict) {
    problems.push(`verdict ${report.verdict} != ${item.verdict}`);
  }
  if (item.outputs && JSON.stringify(report.outputs) !== JSON.stringify(item.outputs)) {
    problems.push(`outputs ${JSON.stringify(report.outputs)} != ${JSON.stringify(item.outputs)}`);
  }
  if (item.modelHas) {
    if (!report.model) problems.push("model missing");
    else if (!item.modelHas.every((part) => report.model.includes(part))) {
      problems.push(`model ${report.model} lacks ${item.modelHas.join(", ")}`);
    }
  }
  if (item.errorHas && !String(report.error || "").includes(item.errorHas)) {
    problems.push(`error ${report.error} lacks ${item.errorHas}`);
  }
  if (problems.length) {
    console.log(`FAIL ${item.name}: ${problems.join("; ")}`);
    failed += 1;
  } else {
    console.log(`ok ${item.name}: ${report.verdict}`);
  }
}

const cert = JSON.parse(certificates(""));
const certChecks = [
  ["drat accepted", cert.drat?.accepted === true],
  ["drat tampered rejected", cert.drat?.tamperedRejected === true],
  ["farkas accepted", cert.farkas?.accepted === true],
  ["farkas tampered rejected", cert.farkas?.tamperedRejected === true],
  ["model accepted", cert.model?.accepted === true],
  ["model tampered rejected", cert.model?.tamperedRejected === true],
];
for (const [name, ok] of certChecks) {
  if (!ok) {
    console.log(`FAIL certificate ${name}`);
    failed += 1;
    }
}
if (!failed) console.log(`engine check passed: ${cases.length} scripts, 6 certificate checks.`);
process.exit(failed ? 1 : 0);
