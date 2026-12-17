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
