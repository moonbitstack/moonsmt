///|
#derive(Eq, Compare, Hash, @debug.Debug)
pub(all) enum Sort {
  Bool
  Int
  Real
  BitVec(Int32)
  Uninterpreted(String)
}

///|
pub impl Show for Sort with fn output(self, logger) {
  logger.write_string(@debug.to_string(self))
}

///|
#derive(Eq)
pub(all) enum Value {
  VBool(Bool)
  VInt(@bigint.BigInt)
  VReal(@moonnum.Fraction)
  VBitVec(width~ : Int32, val~ : UInt64)
  VUninterpreted(String, Int32)
}

///|
pub impl Show for Value with fn output(self, logger) {
  match self {
    VBool(b) => logger.write_string(b.to_string())
    VInt(i) => logger.write_string(i.to_string())
    VReal(r) => logger.write_string(r.to_string())
    VBitVec(width~, val~) => logger.write_string("bv(\{val}, \{width})")
    VUninterpreted(s, id) => logger.write_string("\{s}!\{id}")
  }
}

///|
#derive(Eq, Compare, Hash, @debug.Debug)
pub(all) enum Op {
  Not
  And
  Or
  Xor
  Implies
  Eq
  Add
  Sub
  Mul
  Div
  Mod
  Neg
  Lt
  Le
  Gt
  Ge
  BvAdd
  BvSub
  BvMul
  BvAnd
  BvOr
  BvXor
  BvNot
  BvShl
  BvLshr
  BvAshr
  BvUlt
  BvUle
  BvSlt
  BvSle
  BvConcat
  BvExtract(hi~ : Int32, lo~ : Int32)
  Uf(String)
}

///|
pub type TermId = Int32

///|
#derive(Eq)
pub(all) enum TermNode {
  BoolLit(Bool)
  IntLit(@bigint.BigInt)
  RealLit(@moonnum.Fraction)
  BvLit(width~ : Int32, val~ : UInt64)
  Var(name~ : String, sort~ : Sort)
  App(op~ : Op, args~ : Array[TermId], sort~ : Sort)
  Ite(cond~ : TermId, then_br~ : TermId, else_br~ : TermId, sort~ : Sort)
  Distinct(args~ : Array[TermId])
}

///|
/// Hash-consed term DAG pool.
pub struct TermPool {
  priv nodes : Array[TermNode]
  priv sorts : Array[Sort]
  priv index : Map[String, TermId]
}

///|
pub fn TermPool::new() -> TermPool {
  { nodes: [], sorts: [], index: Map([]), }
}

///|
fn TermPool::intern(
  self : TermPool,
  key : String,
  node : TermNode,
  sort : Sort,
) -> TermId {
  match self.index.get(key) {
    Some(id) => id
    None => {
      let id = self.nodes.length()
      self.nodes.push(node)
      self.sorts.push(sort)
      self.index[key] = id
      id
    }
  }
}

///|
pub fn TermPool::node(self : TermPool, id : TermId) -> TermNode {
  self.nodes[id]
}

///|
pub fn TermPool::sort_of(self : TermPool, id : TermId) -> Sort {
  self.sorts[id]
}

///|
pub fn TermPool::bool_lit(self : TermPool, v : Bool) -> TermId {
  self.intern("b:\{v}", BoolLit(v), Bool)
}

///|
pub fn TermPool::int_lit(self : TermPool, v : @bigint.BigInt) -> TermId {
  self.intern("i:\{v}", IntLit(v), Int)
}

///|
pub fn TermPool::real_lit(self : TermPool, v : @moonnum.Fraction) -> TermId {
  self.intern("r:\{v}", RealLit(v), Real)
}

///|
pub fn TermPool::bv_lit(self : TermPool, width : Int32, val : UInt64) -> TermId {
  let mask = if width >= 64 {
    0xFFFF_FFFF_FFFF_FFFFUL
  } else {
    (1UL << width) - 1UL
  }
  let masked = val & mask
  self.intern("bv:\{width}:\{masked}", BvLit(width~, val=masked), BitVec(width))
}

///|
pub fn TermPool::var_(self : TermPool, name : String, sort : Sort) -> TermId {
  self.intern("v:\{name}:\{sort}", Var(name~, sort~), sort)
}

///|
pub fn TermPool::app(
  self : TermPool,
  op : Op,
  args : Array[TermId],
  sort : Sort,
) -> TermId {
  let arg_key = args.map(a => "\{a}").join(",")
  self.intern(
    "a:\{@debug.to_string(op)}[\{arg_key}]:\{sort}",
    App(op~, args~, sort~),
    sort,
  )
}

///|
pub fn TermPool::ite(
  self : TermPool,
  cond : TermId,
  then_br : TermId,
  else_br : TermId,
) -> TermId {
  let sort = self.sort_of(then_br)
  self.intern(
    "ite:\{cond}:\{then_br}:\{else_br}",
    Ite(cond~, then_br~, else_br~, sort~),
    sort,
  )
}

///|
pub fn TermPool::distinct(self : TermPool, args : Array[TermId]) -> TermId {
  let arg_key = args.map(a => "\{a}").join(",")
  self.intern("distinct:[\{arg_key}]", Distinct(args~), Bool)
}

///|
/// Deterministic step budget for solver execution.
pub(all) struct WorkBudget {
  max_steps : Int32
  mut used : Int32
}

///|
pub fn WorkBudget::new(max_steps~ : Int32 = 100_000) -> WorkBudget {
  { max_steps, used: 0, }
}

///|
pub fn WorkBudget::consume(self : WorkBudget, steps~ : Int32 = 1) -> Bool {
  self.used = self.used + steps
  self.used <= self.max_steps
}

///|
/// Satisfying assignment mapping variable names to concrete values.
pub(all) struct Model {
  values : Map[String, Value]
}

///|
pub fn Model::new() -> Model {
  { values: Map([]), }
}

///|
pub fn Model::get(self : Model, name : String) -> Value? {
  self.values.get(name)
}

///|
#non_exhaustive
pub(all) enum SolverResult {
  Sat(Model)
  Unsat
  Unknown(reason~ : String)
}

///|
#non_exhaustive
#derive(@debug.Debug)
pub(all) suberror SmtError {
  InvalidSort(msg~ : String)
  ParseError(msg~ : String)
  ValidationFailed(msg~ : String)
}

///|
pub impl Show for SmtError with fn output(self, logger) {
  logger.write_string(@debug.to_string(self))
}

///|
/// IPASIR-UP style external theory propagator hook for CDCL SAT and CP-SAT integration.
pub(open) trait TheoryPropagator {
  fn name(Self) -> String
  fn push(Self) -> Unit
  fn pop(Self, Int32) -> Unit
  fn on_assign(Self, Int32) -> Array[Array[Int32]]
  fn check_final(Self) -> Array[Array[Int32]]?
}
