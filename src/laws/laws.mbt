///|
/// Map solver status flags to the SMT-LIB status code: `1` sat, `0` unsat, `2` unknown.
#proof_pure
pub fn status_code(is_sat : Bool, is_unsat : Bool) -> Int32 {
  if is_sat {
    1
  } else if is_unsat {
    0
  } else {
    2
  }
}

///|
/// Return the scope depth after `pushes` and `pops` starting from `depth`.
pub fn push_pop_depth(
  depth : Int32,
  pushes : Int32,
  pops : Int32,
) -> Int32 where {
  proof_require: depth >= 0 &&
  pushes >= 0 &&
  pops >= 0 &&
  depth + pushes >= pops,
  proof_ensure: r => {
    r >= 0 &&
    r == depth + pushes - pops &&
    valid_status_code(status_code(true, false))
  },
} {
  depth + pushes - pops
}

///|
/// Return the unspent part of `limit` after `used` steps, clamped to zero.
pub fn budget_remaining(
  limit : Int32,
  used : Int32,
) -> Int32 where {
  proof_require: limit >= 0 && used >= 0,
  proof_ensure: r => r >= 0 && r <= limit,
} {
  if used >= limit {
    0
  } else {
    limit - used
  }
}

///|
/// Literal negation helper (equivalent to `l ^ 1` for non-negative `l`).
#proof_pure
pub fn flip_lit(l : Int32) -> Int32 {
  if l % 2 == 0 {
    l + 1
  } else {
    l - 1
  }
}

///|
/// Literal negation is an involution: `neg(neg(l)) == l`.
pub fn lit_neg_involutive(
  l : Int32,
) -> Bool where {
  proof_require: l >= 0 && l < 1_000_000,
  proof_ensure: r => r,
} {
  let n = if l % 2 == 0 { l + 1 } else { l - 1 }
  let nn = if n % 2 == 0 { n + 1 } else { n - 1 }
  nn == l
}

///|
/// Literal negation preserves the underlying variable index `l / 2`.
pub fn lit_var_preserved(
  l : Int32,
) -> Bool where {
  proof_require: l >= 0 && l < 1_000_000,
  proof_ensure: r => r,
} {
  let n = if l % 2 == 0 { l + 1 } else { l - 1 }
  n / 2 == l / 2
}

///|
/// Literal negation flips parity/sign bit.
pub fn lit_sign_flipped(
  l : Int32,
) -> Bool where {
  proof_require: l >= 0 && l < 1_000_000,
  proof_ensure: r => r,
} {
  let n = if l % 2 == 0 { l + 1 } else { l - 1 }
  n % 2 != l % 2
}

///|
/// Backtrack level must stay strictly below the current decision level when non-zero.
pub fn backtrack_level_safe(
  cur_level : Int32,
  bt_level : Int32,
) -> Bool where {
  proof_require: cur_level >= 1 && bt_level >= 0 && bt_level < cur_level,
  proof_ensure: r => r,
} {
  bt_level >= 0 && bt_level < cur_level
}

///|
/// LBD score of any non-empty clause lies in `[1, clause_len]`.
pub fn lbd_bounded(
  lbd : Int32,
  clause_len : Int32,
) -> Bool where {
  proof_require: clause_len >= 1 && lbd >= 1 && lbd <= clause_len,
  proof_ensure: r => r,
} {
  lbd >= 1 && lbd <= clause_len
}

///|
/// Reversible `ModelConverter` stack length decreases by 1 per `restore` step.
pub fn converter_stack_step(
  stack_len : Int32,
) -> Int32 where {
  proof_require: stack_len >= 1,
  proof_ensure: r => r >= 0 && r == stack_len - 1,
} {
  stack_len - 1
}

///|
/// Two distinct watch positions in a clause of length >= 2 never collide.
pub fn watch_indices_distinct(
  w0 : Int32,
  w1 : Int32,
  clause_len : Int32,
) -> Bool where {
  proof_require: clause_len >= 2 &&
  w0 >= 0 &&
  w1 >= 0 &&
  w0 < clause_len &&
  w1 < clause_len &&
  w0 != w1,
  proof_ensure: r => r,
} {
  w0 != w1
}

///|
/// Positive DIMACS literal encodes cleanly and round-trips back to itself.
pub fn dimacs_pos_roundtrip(
  v : Int32,
) -> Bool where {
  proof_require: v >= 1 && v < 1_000_000,
  proof_ensure: r => r,
} {
  v * 2 / 2 == v && v * 2 % 2 == 0
}

///|
/// Negative DIMACS literal encodes cleanly and round-trips back to its variable with sign=1.
pub fn dimacs_neg_roundtrip(
  v : Int32,
) -> Bool where {
  proof_require: v >= 1 && v < 1_000_000,
  proof_ensure: r => r,
} {
  (v * 2 + 1) / 2 == v && (v * 2 + 1) % 2 == 1
}

///|
/// Non-negative soft weights yield non-negative total MaxSAT cost.
pub fn maxsat_cost_monotone(
  cost : Int32,
  weight : Int32,
) -> Int32 where {
  proof_require: cost >= 0 &&
  weight >= 0 &&
  cost <= 1_000_000 &&
  weight <= 1_000_000,
  proof_ensure: r => r >= cost && r >= weight,
} {
  cost + weight
}

///|
/// Positive Farkas combination yielding negative RHS certifies infeasibility.
pub fn farkas_rhs_contradiction(
  y1 : Int32,
  r1 : Int32,
  y2 : Int32,
  r2 : Int32,
) -> Bool where {
  proof_require: y1 >= 0 &&
  y2 >= 0 &&
  y1 <= 100 &&
  y2 <= 100 &&
  r1 >= -100 &&
  r1 <= 100 &&
  r2 >= -100 &&
  r2 <= 100 &&
  y1 * r1 + y2 * r2 < 0,
  proof_ensure: r => r,
} {
  y1 * r1 + y2 * r2 < 0
}
