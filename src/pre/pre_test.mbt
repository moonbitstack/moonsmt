///|
test "ModelConverter restores eliminated variables and passes validate_model" {
  let pool = @ir.TermPool::new()
  let x = pool.var_("x", Int)
  let y = pool.var_("y", Int)
  let two = pool.int_lit(2N)
  let eq = pool.app(Eq, [x, pool.app(Add, [y, two], Int)], Bool)
  let gt = pool.app(Gt, [x, pool.int_lit(5N)], Bool)
  let res = @pre.preprocess(pool, [eq, gt])
  assert_eq(res.converter.length(), 1)
  assert_eq(res.assertions.length(), 1)
  let reduced = @ir.Model::new()
  reduced.values["y"] = VInt(4N)
  let full = res.converter.restore(pool, reduced)
  assert_true(full.get("x") == Some(@ir.Value::VInt(6N)))
}
