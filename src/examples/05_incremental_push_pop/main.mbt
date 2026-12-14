///|
fn main {
  let ctx = @moonsmt.SmtContext::new()
  let x = ctx.declare_const("x", @ir.Sort::Int)
  let five = ctx.pool.int_lit(5N)
  let ten = ctx.pool.int_lit(10N)
  // Base frame: x >= 5
  ctx.assert_term(ctx.pool.app(@ir.Op::Ge, [x, five], @ir.Sort::Bool))
  ctx.push()
  // Inner frame: x <= 3 (contradicts x >= 5)
  let three = ctx.pool.int_lit(3N)
  ctx.assert_term(ctx.pool.app(@ir.Op::Le, [x, three], @ir.Sort::Bool))
  let r1 = ctx.check_sat(budget=@ir.WorkBudget::new(max_steps=5000))
  ctx.pop()
  // Back to base frame + x <= 10 (SAT)
  ctx.assert_term(ctx.pool.app(@ir.Op::Le, [x, ten], @ir.Sort::Bool))
  let r2 = ctx.check_sat(budget=@ir.WorkBudget::new(max_steps=5000))
  println(
    "moonsmt 05_incremental_push_pop: inner_unsat=\{r1 is @ir.SolverResult::Unsat} outer_sat=\{r2 is @ir.SolverResult::Sat(_)}",
  )
}
