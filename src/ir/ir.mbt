///|
/// Sort of a first-order term.
#derive(Eq, Compare, Hash, @debug.Debug)
pub(all) enum Sort {
  Bool
  Int
  Real
  BitVec(Int32)
  Str
  Uninterpreted(String)
}

///|
pub impl Show for Sort with fn output(self, logger) {
  logger.write_string(@debug.to_string(self))
}

///|
/// Concrete value assigned to a variable by a `Model`.
#derive(Eq)
pub(all) enum Value {
  VBool(Bool)
  VInt(@bigint.BigInt)
  VReal(@moonnum.Fraction)
  VBitVec(width~ : Int32, val~ : UInt64)
  VString(String)
  VUninterpreted(String, Int32)
}

///|
pub impl Show for Value with fn output(self, logger) {
  match self {
    VBool(b) => logger.write_string(b.to_string())
    VInt(i) => logger.write_string(i.to_string())
    VReal(r) => logger.write_string(r.to_string())
    VBitVec(width~, val~) => logger.write_string("bv(\{val}, \{width})")
    VString(s) => logger.write_string("\"\{s}\"")
    VUninterpreted(s, id) => logger.write_string("\{s}!\{id}")
  }
}

///|
/// Operator of an application term node.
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
  BvUdiv
  BvUrem
  BvSdiv
  BvSrem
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
  StrLen
  StrConcat
  StrContains
  StrPrefixOf
  StrSuffixOf
  StrInRe(String)
  StrToCode
  StrFromCode
  StrIsDigit
  Uf(String)
}

///|
/// Identifier of a term inside a `@ir.TermPool`.
pub type TermId = Int32

///|
/// Hash-consed term node stored in a `TermPool`.
#derive(Eq)
pub(all) enum TermNode {
  BoolLit(Bool)
  IntLit(@bigint.BigInt)
  RealLit(@moonnum.Fraction)
  BvLit(width~ : Int32, val~ : UInt64)
  StrLit(String)
  Var(name~ : String, sort~ : Sort)
  App(op~ : Op, args~ : Array[TermId], sort~ : Sort)
  Ite(cond~ : TermId, then_br~ : TermId, else_br~ : TermId, sort~ : Sort)
  Distinct(args~ : Array[TermId])
}

///|
/// Hash-consed term DAG pool backed by `@stlseq.Arena`.
pub struct TermPool {
  priv nodes : @stlseq.Arena[TermNode]
  priv sorts : Array[Sort]
  priv index : Map[String, TermId]
}

///|
/// Create an empty hash-consed term pool.
pub fn TermPool::new() -> TermPool {
  { nodes: @stlseq.Arena::new(), sorts: [], index: Map([]), }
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
      let aid = self.nodes.alloc(node)
      let id = aid.index()
      self.sorts.push(sort)
      self.index[key] = id
      id
    }
  }
}

///|
/// Return the node interned at `id`.
pub fn TermPool::node(self : TermPool, id : TermId) -> TermNode {
  self.nodes.at({ index: id, })
}

///|
/// Return the number of distinct terms in the pool.
pub fn TermPool::length(self : TermPool) -> Int32 {
  self.nodes.length()
}

///|
/// Return the sort of the term interned at `id`.
pub fn TermPool::sort_of(self : TermPool, id : TermId) -> Sort {
  self.sorts[id]
}

///|
/// Intern a boolean literal.
pub fn TermPool::bool_lit(self : TermPool, v : Bool) -> TermId {
  self.intern("b:\{v}", BoolLit(v), Bool)
}

///|
/// Intern an arbitrary-precision integer literal.
pub fn TermPool::int_lit(self : TermPool, v : @bigint.BigInt) -> TermId {
  self.intern("i:\{v}", IntLit(v), Int)
}

///|
/// Intern an exact rational literal.
pub fn TermPool::real_lit(self : TermPool, v : @moonnum.Fraction) -> TermId {
  self.intern("r:\{v}", RealLit(v), Real)
}

///|
/// Intern a string literal.
pub fn TermPool::str_lit(self : TermPool, s : String) -> TermId {
  self.intern("s:\{s}", StrLit(s), Str)
}

///|
/// Intern a bit-vector literal masked to `width` bits.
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
/// Intern a named variable of the given sort.
pub fn TermPool::var_(self : TermPool, name : String, sort : Sort) -> TermId {
  self.intern("v:\{name}:\{sort}", Var(name~, sort~), sort)
}

///|
/// Intern an application of `op` to `args` with result sort `sort`.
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
/// Intern a conditional term, taking its sort from `then_br`.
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
/// Intern a predicate asserting that all `args` are pairwise distinct.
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
/// Create a fresh step budget with `max_steps` units.
pub fn WorkBudget::new(max_steps~ : Int32 = 100_000) -> WorkBudget {
  { max_steps, used: 0, }
}

///|
/// Charge `steps` units and return whether the budget stays within its limit.
pub fn WorkBudget::consume(self : WorkBudget, steps~ : Int32 = 1) -> Bool {
  self.used = self.used + steps
  self.used <= self.max_steps
}

///|
/// Deterministic solver configuration merged via `@moonknob`.
#derive(Eq, @debug.Debug)
pub(all) struct SolverConfig {
  max_steps : Int32
  seed : UInt64
  random_branch_prob : Double
  phase_saving : Bool
}

///|
/// Default configuration: 100000 steps, seed 0, no random branching, phase saving enabled.
pub fn SolverConfig::default() -> SolverConfig {
  {
    max_steps: 100_000,
    seed: 0UL,
    random_branch_prob: 0.0,
    phase_saving: true,
  }
}

///|
/// Optional overrides for `SolverConfig`, merged with `@moonknob` conflict rules.
pub(all) struct SolverConfigPatch {
  max_steps : Int32?
  seed : UInt64?
  random_branch_prob : Double?
  phase_saving : Bool?
}

///|
/// Create a patch that overrides no field.
pub fn SolverConfigPatch::empty() -> SolverConfigPatch {
  { max_steps: None, seed: None, random_branch_prob: None, phase_saving: None, }
}

///|
/// Combine this configuration with a patch using `@moonknob` conflict rules.
pub fn SolverConfig::merge(
  self : SolverConfig,
  patch : SolverConfigPatch,
  wins~ : @moonknob.Wins = Extra,
  on_clash~ : @moonknob.OnClash[SolverConfig] = Ignore,
) -> SolverConfig {
  let m = @moonknob.Merge::new(wins)
  let merged : SolverConfig = {
    max_steps: m.pick("max_steps", self.max_steps, patch.max_steps),
    seed: m.pick("seed", self.seed, patch.seed),
    random_branch_prob: m.pick(
      "random_branch_prob",
      self.random_branch_prob,
      patch.random_branch_prob,
    ),
    phase_saving: m.pick("phase_saving", self.phase_saving, patch.phase_saving),
  }
  m.settle(on_clash, self, merged, "SolverConfig")
}

///|
/// Create a fresh `WorkBudget` sized to `max_steps`.
pub fn SolverConfig::budget(self : SolverConfig) -> WorkBudget {
  WorkBudget::new(max_steps=self.max_steps)
}

///|
/// Satisfying assignment mapping variable names to concrete values.
pub(all) struct Model {
  values : Map[String, Value]
}

///|
/// Create an empty model.
pub fn Model::new() -> Model {
  { values: Map([]), }
}

///|
/// Look up the value assigned to `name`.
pub fn Model::get(self : Model, name : String) -> Value? {
  self.values.get(name)
}

///|
/// Result of a satisfiability check.
#non_exhaustive
pub(all) enum SolverResult {
  Sat(Model)
  Unsat
  Unknown(reason~ : String)
}

///|
/// Error raised while parsing, sorting, or validating SMT formulas.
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
  /// Short identifier of the propagator.
  fn name(Self) -> String
  /// Save propagator state for a new incremental scope.
  fn push(Self) -> Unit
  /// Restore propagator state `count` scopes back.
  fn pop(Self, Int32) -> Unit
  /// Return conflict clauses triggered by assigning literal `lit`, or `[]`.
  fn on_assign(Self, Int32) -> Array[Array[Int32]]
  /// Return a final conflict clause when the assignment is inconsistent, or `None`.
  fn check_final(Self) -> Array[Array[Int32]]?
}
