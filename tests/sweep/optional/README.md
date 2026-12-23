# Feature: Optional values

A feature of the rule loop (#1332)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)),
beside [tuples](../tuples/README.md). It covers `Optional[T]`: how a value
or `None` becomes one, how it is tested and read, and when what it holds
is copied and destroyed. It combines with the same settled rules as
tuples: [operand-order](../operand-order/README.md) (#1582),
[transfers](../transfers/README.md) (#1594) and
[destruction](../destruction/README.md) (#1592).

## Rule

This rule explains the recorded result of every probe in this folder
(steps 1 to 3 of the loop). The first hypothesis said that an `Optional`
is a list of at most one element with other names for its operations. The
probes kept that for references into it and for its deaths, and made
precise which values become one without being asked.

1. **Making one.** `Optional[T](x)` holds `x`, converted to `T` as an
   argument is (`a_ctor_float`, `a_ctor_list`, `a_ctor_nested_int`;
   `noMatchingInit` when it does not fit, `a_ctor_wrong`).
   `Optional(x)` takes `T` from `x` (`a_ctor_infer`). `Optional[T]()` and
   `Optional[T](None)` are empty (`a_ctor_empty`, `a_ctor_none`).
2. **Conversion.** Where an `Optional[T]` is expected, by a typed
   variable, an assignment, an argument, a `return`, an element of a
   typed literal or a field, `None` gives the empty one and a value whose
   own type is `T` one that holds it (`a_typed*`, `a_param`, `a_return`,
   `a_list`, `a_struct_arg`).
   - The value makes no other conversion on the way. A literal counts as
     its default type: `3` fits `Optional[Int]`, but not
     `Optional[Float64]`, `Optional[Int8]` or `Optional[Optional[Int]]`,
     and `[1, 2]`, an `Array`, does not fit `Optional[List[Int]]`
     (`a_typed_float`, `a_typed_int8`, `a_typed_nested_int`,
     `a_typed_list`, `a_param_struct_conv`; `typeMismatch`,
     `noMatchingInit` for the list literal).
   - In a conditional expression where one is expected, each arm converts
     alone, `3 if c else None` (`a_ternary_none`, `a_ternary_var`).
     Without that, `Int` and `None` do not merge, but an `Optional` and
     `None` do (`a_ternary_untyped`, `a_ternary_optionals`,
     `a_list_infer`).
   - An overload that takes `T` itself is preferred (`a_overload`). A
     `mut` parameter takes only an `Optional` (`a_param_mut_int`).
   - Nothing converts back: an `Optional[Int]` where an `Int` or a `Bool`
     is expected is `typeMismatch` (`a_to_int`, `a_to_bool`,
     `a_pass_optional_as_int`, `b_assert`), and it has none of the
     operators of `T` (`a_add`, `b_lt`, `missingMethod`).
3. **Testing.** In a condition, under `not` and in `and` and `or`, an
   `Optional` is true when it holds a value, whatever that value is:
   `Optional[Bool](False)` is true (`b_if`, `b_bool_false`, `b_not`,
   `b_and*`, `b_while`). `o or p` between two of one type gives one of
   the two (`b_or_value`, `b_and_optionals`), and `o or True` a `Bool`
   (`b_or_type`). `o is None`, `o is not None`, `o == None` and
   `None == o` test for the empty one, for any `T` (`b_is_none_M`,
   `b_eq_T`), but `None is o` is `missingMethod` (`b_none_is`). `o == x`
   compares two of one type, or one with a value of `T`: two empty ones
   are equal, an empty and a full one are not. It needs a `T` that can be
   compared (`b_eq_*`, `noMatchingMethod`).
4. **`value()`** is a reference to what `o` holds, and a place: it can be
   read, assigned, changed and passed `mut` when `o` can change
   (`c_value_store`, `c_value_aug`, `c_value_mut`, `c_value_method`;
   `immutablePlace` in `c_value_readonly`). It follows the rule of an
   element of a list:
   - It cannot be moved out, `transferFromElement` (`d_value_move`). A
     copy follows the transfers rule (`d_value_out_*`).
   - Assigning to `o` whole, passing `o` `mut` or taking its value ends
     every reference into it (`h_ref_none`, `h_ref_take`,
     `h_ref_mut_call`, `h_print_value_take`, `invalidatedReference`), and
     storing through `value()` does not (`h_ref_value_store`,
     `h_ref_method`). Passing it `mut` beside `o`, or beside itself, is
     `argumentExclusivity` (`h_two_mut`, `h_mut_whole`).
   - It cannot be returned as a reference with the origin of `o`
     (`e_ret_value_ref`, `escapingReference`).
   - On an empty `Optional` the program fails where the call runs, before
     the operation that uses the result, so nothing of that operation is
     printed (`c_value_empty*`, `c_value_empty_order`), also when the
     result is not used, stored to or bound (`c_value_empty_unused`,
     `c_value_empty_store`, `c_value_empty_ref`). It is not an error that
     `try` catches, and nothing is destroyed on the way out
     (`c_value_empty_try`, `c_value_empty_deaths`).
5. **Other members.**
   - `o[]` is `value()` that raises on an empty `Optional`, so it needs a
     function that raises or a `try` (`c_index*`, `raisingCall`).
   - `o.take()` moves the value out and leaves `o` empty (`c_take*`). It
     needs a variable that can change (`c_take_readonly`,
     `c_take_result`). On an empty one the program fails as `value()`
     does, with the message for its own name (`c_take_empty*`).
   - `o.or_else(d)` gives the value or `d`. It takes both by value: `d`
     is always evaluated, `o` is copied when it is used later and moved
     when not or with `o^`, and the one not chosen dies in the call
     (`c_orelse_*`; `implicitCopy` for a `T` that cannot be copied,
     `c_orelse_M`).
   - `o.unsafe_value()` and `o.unsafe_take()` do not test for the empty
     one, `o.map(f)` applies a function, and `for x in o` runs once or
     never, on a copy of `o` (`c_unsafe_*`, `c_map`, `c_iter*`).
6. **Copies and deaths.** `Optional[T]` can be copied when `T` can, and
   moved always (`d_copy_*`, `d_move_*`). A conversion takes its value as
   a `var` parameter does: a copy, a move at the last use or with `^`
   (`d_wrap_*`), so a type that cannot be copied needs `^`, even for a
   parameter that only reads the `Optional` (`e_param_read_M`,
   `e_return_local_M`).
   - The value dies with the `Optional`, after its last use, a test
     included: in `if o:` that uses `o` last, before the branch runs
     (`e_bool_last`). An empty one prints nothing.
   - `o = x` and `o = None` replace a variable: the old value dies after
     its own last use, which may be before the assignment (`e_none`,
     `e_reassign`). `o.value() = x` replaces an element: the old value
     dies right before the new one is written (`e_value_store*`).
7. **Printing.** `print` writes the value alone, or `None`, inside a list
   or a tuple too (`a_ctor*`, `a_list`, `f_print_*`), when `T` can be
   printed (`f_print_M`, `notPrintable`).

`None` on its own is a value of type `None`, which cannot be printed
(`a_none_var`). `Optional` alone, on a variable, takes `T` from the value
(`a_bare`); `Optional[]` and `Optional[Int, Bool]` are `arityMismatch`
(`a_type_noargs`, `a_type_two`).

The random programs of [tuples](../tuples/README.md#tested-by-prediction)
test rules 2, 4, 5 and 6 with tuples.

## Probes

`T` prints when it is made, copied (a copy adds 100 to its number) and
destroyed; `M` is the same but cannot be copied; `N` can be neither copied
nor moved.

- `a_*`: making one, types and conversions; `b_*`: tests and comparisons;
  `c_*`: the members, the empty one included.
- `d_*`: copies and moves; `e_*`: deaths, assignments, parameters, returns
  and nesting in structs, lists and tuples; `f_*`: printing.
- `h_*`: references and two arguments; `i_*`: `List.try_index` (#1213)
  and uses in larger programs; `v_*`: what is never read.

## Status

The model has `Optional` as a struct over a hidden list of at most one
element, which gives rules 4 and 6. It agrees on 290 of the 300 probes, all
but the ones that `behind.json` lists, and on the random programs of
[tuples](../tuples/README.md#tested-by-prediction), 2,000 of them with
`Optional`. The rest, by cause:

- A member of a temporary's value (#1599: `c_value_temp`).
- `for x in o`, `o.map(f)`, `in` and `List.try_index` (`c_iter*`, `c_map`,
  `b_in_list`, `i_try_index`).
- The error of an empty one names a number type besides `Int` as
  `SIMD[DType.float16, 1]`, as it does `Int`; the model names it `Float16`
  (`c_empty_names`, found by a generated program, #1866).
- `o.or_else(e)`, as the last use of an `o` that holds a value whose copy
  only copies its bytes, copies the value, and the one in `o` dies then; the
  model moves it out (`c_orelse_trivial`, #1866).
- Arguments that convert to `Optional` are converted after all the arguments of
  the call are evaluated, as rule 5 of [implicit](../implicit/README.md) says,
  so they die before a temporary beside them. The model converts each where it
  stands (`c_args_converted`, found by a generated program, #177).
