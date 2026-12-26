# Feature: vectorize

A feature of the rule loop (#2054)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)):
`vectorize` of `std.algorithm`, which calls a function with a width in
brackets, once for each group of elements. 76 public programs of 14
repositories use it. Its relatives `tile` and `unswitch` are in no public
program that was counted. It combines with closures
([closures](../closures/README.md), #937) and vectors
([simd](../simd/README.md), #1813).

## Rule

This rule explains the recorded result of every probe in this folder
(steps 1 to 3 of the loop). The first hypothesis was that `unroll_factor`
never changes the calls. That is so for a size of zero or more, but not for
**a negative size, which the library rounds down as an unsigned number**.

1. **The calls.** `vectorize[W](n, f)` calls `f[W](i)` for `i` = 0, `W`,
   2`W`, … while a whole group fits, and then `f[1](i)` for each index left
   (`v_basic`, `v_sizes_*`, `v_functional`). For `W` = 1 there is only the
   first kind.
2. **A size known at compile time.** `vectorize[W, size=n](f)` has one
   difference: when the number of indices left is a power of two, it calls
   `f` once with that number as its width, not once for each (`v_size`,
   `v_sizes_*`).
3. **A function of two arguments,** `f[w](i, evl)`, gets the width `W` in
   every call, and the number of indices to handle: `W`, or in the last call
   the rest, if there is one (`v_evl`). It has no form with `size=`
   (`v_evlsize`).
4. **`unroll_factor=U`** changes none of these calls when `n` is not negative
   (`v_unroll`, `v_sizes_*`).
5. **A negative size.** Let `down(n, k)` be `n` less the remainder of `n`,
   read as an unsigned number of 64 bits, by `k`. The calls are `f[W](i)` for
   `i` from 0 up to `down(n, W*U)`, then for `i` from there up to `down(n, W)`
   in steps of `W`, then `f[1](i)` from there up to `n`. For `n` ≥ 0 this is
   point 1. For `n` = -3 and `W` = 4 it is the one call `f[1](-4)` (`v_neg`,
   `v_negs`: 36 combinations). A negative `size=` is `violatedConstraint`
   (`v_neg_param`).
6. **Constraints.** `W` and `U` must be at least 1 (`v_zero`, `v_negw`,
   `v_unroll0`: `violatedConstraint`). `W` is required and an `Int`
   (`v_nowidth`: `noMatchingInit`), and so is a variable in the brackets
   (`v_floatwidth`, `vl_unroll_variable`).
7. **The function** has one parameter in brackets and one or two arguments of
   type `Int`, whose names do not matter (`v_names`). It is a nested
   function, one of the file, or a `lambda` (`v_top`, `v_lambda`,
   `v_inline`), and may capture (`v_mut`, `v_imm`, `v_varcap`). It may not
   raise, return a value or have other parameters (`v_raises`, `v_result`,
   `v_partial`), and a type with `__call__` is none (`v_struct`). Anything
   else is `noMatchingInit` (`vl_number`), as are a size that is no `Int`
   (`v_literal`, `vl_narrow`, `vl_text`) and the arguments in the other order
   (`v_order_old`). The arguments are named `size` and `closure` (`v_kw`,
   `v_kwbad`), and `W` has no name (`v_kwwidth`).
8. **Order.** The size is evaluated once, before the first call (`v_order`).
   The function is read, not copied, so what it captured dies when the
   function does (`v_varcap2`, `v_xfer`).
9. It runs at compile time too (`v_comptime`), and is in
   `std.algorithm.functional` as well (`v_functional`, `v_module`).

## In the model

A call stands for the loops of points 1 to 5, with the assertions of point 6
(`Parse/Vectorize`), since no type of the model can say that a function has
brackets of its own. The model reads a call that is a statement of its own, also after `;`, `:` or `_ =`
(`vs_*`), but not one whose `None` is kept or returned (`vs_kept`, `vs_returned`, #1329), and gives
the function by its name or as a `lambda` (`v_lambda`, `vl_lambda`), which stands
for a function declared before the loops.
