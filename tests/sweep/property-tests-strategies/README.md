# Property tests: strategies

The second part of the feature of [property tests](../property-tests/README.md)
(#2508): what a strategy is, those of the library, and when their values
move and end. `rand_int`, `rand_bool` and the draws are those of its rule.

## Rule

1. **A strategy** is a value of a type that conforms to `Strategy`: it has a
   `comptime Value`, which is `Copyable` and `Deinitable`, and a method
   `value(mut self, mut rng: Rng) raises -> Self.Value`. The usual freedom of a
   conformance holds: `self` and `rng` may be read only, and the method need not
   raise, may name its result and may have overloads (`ow_nonraising`,
   `ow_read_*`, `ow_out_result`, `ow_overloaded_value`). But it raises no typed
   error, has no further parameter, is not static, and takes neither `self` nor
   `rng` as `var` or `ref` (`ow_typed_raise`, `ow_extra_param`,
   `ow_static_value`, `ow_var_self`, `ow_ref_self`, `ow_var_rng`). The trait is
   `Movable` and `Deinitable` (`de_moves*`).
   - A trait of the program can extend it and give `value` a body
     (`ow_trait_extends`, `ow_trait_default_method`). If that trait gives the
     type, `comptime Value = Int`, then `value` still gives an `Int`, but `test`
     takes no function of an `Int`: the `Value` keeps its own name, as in
     point 9 of [associated-types](../associated-types/README.md)
     (`ow_trait_default_value`, `ow_trait_value_lambda`,
     `ow_trait_value_list`). An alias is just its type (`ow_value_alias`).
2. **Strategies of the library.** Each is a static method. The arguments but
   the first of a list's have names only (`*_pos`). None can be copied, and
   each needs a variable to give a value (`sv_copy*`, `sv_temporary`).

   | Call | Its `value` |
   | --- | --- |
   | `SIMD[dtype, n].strategy(min=, max=)` | `n` times `rand_scalar[dtype]`, from the first element on (`sv_*`). Bounds in the wrong order are an error of `value`, not of `strategy` (`sv_swapped`) |
   | `List[T].strategy(inner, min_len=0, max_len=Int.MAX)` | a list of `inner`'s values (`ls_*`) |
   | `String.strategy(min_len=0, max_len=Int.MAX, unicode=False, only_printable=False)` | a text (`st_*`) |
   | `String.ascii_strategy(min_len=, max_len=, only_printable=)`, `String.utf8_strategy(min_len=, max_len=)` | the same, with `unicode` settled (`st_ascii`, `st_utf8`) |
   | `Codepoint.strategy(unicode=False, only_printable=False)` | a code point (`cp_value`). It has the method, but does not conform to `Strategy`: `test` and `List.strategy` reject it (`cp_test`, `cp_list`) |

   - `Int`, `UInt` and every `Scalar` are vectors of length 1. `Bool`,
     `Optional`, `Dict`, `Array` and `Tuple` have no `strategy`
     (`sv_boolname`, `sv_no_*`). A bound tells the type of the elements but not
     their number (`sv_scalar_open`, `sv_open_vector`).
   - `T` of the list is not used: `List[Int].strategy(Int8.strategy())` gives a
     `List[Int8]` (`ls_mismatch`). It must be there (`ls_bare`).
3. **Lengths.** A negative length, or `min_len > max_len`, raises
   `Invalid min/max for list length`, or `string length`, when the strategy is
   made (`ls_swapped`, `ls_negative*`, `st_swapped`). So `strategy` of a
   list or a text raises (`ls_noraise`, `st_noraise`) and that of a vector
   or a code point does not. Then `max_len` is at most 100.
   - **A list** has `min_len` values, and after them one more for as long as it
     is shorter than `max_len` and `rand_bool` gives `True` with the
     probability `1 - 1 / (1 + a)`, where `a` is `(min_len + max_len) / 2`.
     The question comes before each value, and is not asked at the full
     length (`ls_lengths`, `ls_min*`, `ln_chance`). A `min_len` above
     100 gives just that length (`ls_long*`).
   - The list starts as `List(capacity=min_len)` and gets its values by
     `append`. So its capacity is `min_len`, doubled when it was full
     (`ls_capacity*`).
   - **A text** has `rand_int(min=min_len, max=max_len)` code points
     (`st_lengths`). So a `min_len` above 100 makes every `value` raise
     `invalid min/max` (`st_long*`). Each code point is one number: from
     0 to 127, from 32 to 126 with `only_printable`, and from 32 to 65535 with
     `unicode`, where one from 0xD800 to 0xDFFF is drawn again and
     `only_printable` changes nothing (`st_unicode*`, `st_codepoints_long`,
     `cp_value`).
4. **Moves and ends.**
   - The strategy is taken over and dies when `test` ends, also with an error
     (`de_order*`, `de_no_runs`). It moves once into that of a list, and nowhere
     else (`de_moves_read`).
   - Each value moves once, into the call, and is never copied. It dies there,
     before the next is made, unless `f` keeps it (`de_moves*`,
     `de_value_stored`).
   - A value of a list moves once into it, and **again each time the list
     grows**, as with any `append` (`de_list_grow*`). It does not when
     `min_len` is the length (`de_moves_read`). When `value` raises, the values
     that the list has die, from the first on (`de_list_raise`,
     `de_list_grow_ends`).
   - A closure is not copied or moved. It ends at its own last use, or with
     `f^` as an argument when `test` has returned, both after the strategy
     (`de_closure_owned`, `de_closure_moved`, `de_closure_ends_error`,
     `de_order_strategy_function`).
