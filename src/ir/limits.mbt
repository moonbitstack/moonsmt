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
/// Return the number of unspent steps remaining (clamped to zero).
pub fn WorkBudget::remaining(self : WorkBudget) -> Int32 {
  if self.used >= self.max_steps {
    0
  } else {
    self.max_steps - self.used
  }
}

///|
/// Resource quotas governing CDCL, cutting-plane, and bit-blasting effort.
#derive(Eq, @debug.Debug)
pub(all) struct SolverLimits {
  max_steps : Int32
  max_conflicts : Int32
  max_learnt : Int32
  max_cuts : Int32
  max_blast_clauses : Int32
}

///|
/// Default deterministic resource quotas.
pub fn SolverLimits::default() -> SolverLimits {
  {
    max_steps: 100_000,
    max_conflicts: 50_000,
    max_learnt: 8_192,
    max_cuts: 64,
    max_blast_clauses: 65_536,
  }
}

///|
/// Optional overrides for `SolverLimits`, merged via `@moonknob`.
pub(all) struct SolverLimitsPatch {
  max_steps : Int32?
  max_conflicts : Int32?
  max_learnt : Int32?
  max_cuts : Int32?
  max_blast_clauses : Int32?
}

///|
/// Create a limits patch overriding no field.
pub fn SolverLimitsPatch::empty() -> SolverLimitsPatch {
  {
    max_steps: None,
    max_conflicts: None,
    max_learnt: None,
    max_cuts: None,
    max_blast_clauses: None,
  }
}

///|
/// Merge a `SolverLimitsPatch` into these limits using `@moonknob` rules.
pub fn SolverLimits::merge(
  self : SolverLimits,
  patch : SolverLimitsPatch,
  wins~ : @moonknob.Wins = Extra,
  on_clash~ : @moonknob.OnClash[SolverLimits] = Ignore,
) -> SolverLimits {
  let m = @moonknob.Merge::new(wins)
  let merged : SolverLimits = {
    max_steps: m.pick("max_steps", self.max_steps, patch.max_steps),
    max_conflicts: m.pick(
      "max_conflicts",
      self.max_conflicts,
      patch.max_conflicts,
    ),
    max_learnt: m.pick("max_learnt", self.max_learnt, patch.max_learnt),
    max_cuts: m.pick("max_cuts", self.max_cuts, patch.max_cuts),
    max_blast_clauses: m.pick(
      "max_blast_clauses",
      self.max_blast_clauses,
      patch.max_blast_clauses,
    ),
  }
  m.settle(on_clash, self, merged, "SolverLimits")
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
/// Tri-state error classification aligned with resilience boundaries.
#derive(Eq, @debug.Debug)
pub(all) enum ErrorKind {
  Refused
  Exceeded
  Broken
}

///|
/// Error raised while parsing, sorting, or validating SMT formulas.
#non_exhaustive
#derive(@debug.Debug)
pub(all) suberror SmtError {
  InvalidSort(msg~ : String)
  ParseError(msg~ : String)
  BudgetExceeded(msg~ : String)
  ValidationFailed(msg~ : String)
}

///|
pub impl Show for SmtError with fn output(self, logger) {
  logger.write_string(@debug.to_string(self))
}

///|
/// Classify an `SmtError` into `Refused`, `Exceeded`, or `Broken`.
pub fn SmtError::kind(self : SmtError) -> ErrorKind {
  match self {
    InvalidSort(_) | ParseError(_) => Refused
    BudgetExceeded(_) => Exceeded
    ValidationFailed(_) => Broken
  }
}
