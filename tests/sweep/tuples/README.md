# Feature: tuples

A feature of the rule loop (#1332)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)),
beside [optional](../optional/README.md). It covers the tuple literal, the
`Tuple[...]` type, indexing with a constant, unpacking, and what a tuple
does with the values it holds. It combines with settled rules: the order
of operands ([operand-order](../operand-order/README.md), #1582), copies
and moves ([transfers](../transfers/README.md), #1594), deaths
([destruction](../destruction/README.md), #1592) and the type of a literal
([literal-types](../literal-types/README.md), #1598).

## Rule

This rule explains the recorded result of every probe in this folder
(steps 1 to 3 of the loop). The first hypothesis said that a tuple is a
struct whose fields are named by numbers. The probes kept that for its
type, its copies and its borrows, but an element is replaced and dies as
an element of a list does, and unpacking has rules of its own.

1. **Literal and type.** `(a, b)` is a tuple, with or without the
   parentheses on the right of `=` and after `return` (`a_noparen`,
   `e_return_noparen`). A comma after the last element is allowed and
   makes a tuple of one, `(7,)` or `7,`; `(7)` is just `7`, and `()` is
   the empty tuple (`a_lit0`, `a_lit1`, `a_one_unparen`, `a_paren_only`).
   Its type is `Tuple[A, B]`. `(A, B)` is not a type (`valueAsType`,
   `a_typed_paren`, `e_return_paren_type`). `Tuple` alone, on a variable,
   takes its parameters from the value (`a_typed_bare`).
2. **What the elements are.** The elements are evaluated as those of a
   list literal are, by the operand-order rule (`f_order_*`,
   `f_getters*`, `f_copy_calls`).
   - Where a tuple type is expected, by a typed `var`, an assignment, a
     `return` or an element of a literal that has a type itself, each
     element is converted to its own type as if assigned to a variable of
     it, so `var t: Tuple[Float64, List[Int]] = (1, [2])` is accepted
     (`a_typed_float`, `a_typed_list`, `a_assign_ctx`, `a_return_ctx`,
     `a_list_ctx`). `Tuple[A, B](x, y)` does the same (`a_ctor_*`), but
     what does not fit there is `noMatchingInit`.
   - Everywhere else, an argument of a function, a method or an
     initializer included, the literal takes the types its elements have
     on their own, and the tuple must then have exactly the type of the
     parameter: `f((1, 2))` is `typeMismatch` for a
     `Tuple[Int, Float64]` (`g_param_tuple_conv`, `a_param_list`,
     `a_append_ctx`; `noMatchingInit` for an initializer,
     `a_struct_ctx`). The initializer of `Optional` is no exception:
     `Optional[Tuple[Int128, Int128]]((1, 2))` is `noMatchingInit`
     (`ol_*`).
   - A tuple that is a value already never converts to another tuple type
     (`a_typed_swapped_var`, `a_typed_optional_var`). Another count of
     elements, or an element that does not fit, is `typeMismatch`
     (`a_typed_fewer`, `a_typed_wrong*`, `e_return_*`).
3. **Index.** `t[K]` takes an `Int` that is known when the program is
   compiled: a literal, or arithmetic and a conditional expression on
   literals (`b_constexpr*`, `b_expr_mod`, `b_cond_index`).
   - Anything that reads a variable, a parameter, a field or an element
     is `valueAsType`, even when all elements have one type (`b_var`,
     `b_param`, `b_loop_index`, `b_len_index`, `b_elem_index`), reading
     and storing alike (`b_store_var`, `b_aug_var`). A function
     can be called there on constants: it runs when the program is
     compiled, so what it prints is not printed (`b_call`). The type of the
     element is then known only if all elements have one type. Else nothing can
     be done with it: it is `notPrintable`, no value fits it and it has no
     members (`ti_01`, `ti_07`, `ti_21`), and a function that raises is
     `raisingCall` (`ti_04`). A conditional expression on a literal chooses its
     operand and calls nothing (`ti_09`). An index of another type
     is `typeMismatch` (`b_bool`, `b_string`, `b_slice`).
   - An index is one argument: `t[]` and `t[0, 1]` are `arityMismatch`
     (`b_none_index`, `b_two`, `tn_l3` to `tn_l5`, `tn_l8`), and an index by keyword
     is `unexpectedKeyword`.
   - `t[K]` has the type of element `K`. An index past the end or below
     zero is an error of instantiation: `constantIndexOutOfBounds` or
     `negativeIndex`, reported only in a function that the program can
     call, on a branch never taken too (`b_oob*`, `b_neg*`,
     `b_oob_dead_branch`, `b_oob_unused_fn`), and after every error of
     types (`b_oob_after_type_error`). There is no counting from the end.
   - The type of such an element is the type of all the elements when
     they share one. Otherwise, as for `()`, it is an unknown type that
     does nothing, so what the program does with the element is the
     error: printing it is `notPrintable`, copying it `implicitCopy`, an
     operator `missingMethod`, a conversion `typeMismatch`
     (`b_oob_mixed`, `b_oob_var_mixed`, `b_oob_add`, `b_oob_arg`,
     `b_oob_empty`); `_ = t[2]` keeps `constantIndexOutOfBounds`
     (`b_oob_discard`).
4. **An element is a place.** `t[K]` can be read, assigned, changed by an
   operator, passed `mut` or bound by `ref` when `t` can change
   (`b_store`, `b_aug`, `b_mut`, `h_ref`; `immutablePlace` in
   `b_read_only`).
   - Two different elements are two places, as two fields are: both can
     be passed `mut` to one call (`h_mut_two`, `h_swap`). The same
     element twice, or an element and the tuple, is `argumentExclusivity`
     (`h_mut_same`, `h_mut_whole`).
   - A reference into an element survives a store to the tuple
     (`h_ref_whole_store`) or to another element, and a growing list in
     another element (`h_ref_list_grow_other`); it is
     `invalidatedReference` only where it points into a list that grows
     (`h_ref_list_grow`).
   - An element cannot be moved out, `t[0]^` is `transferFromElement`
     (`d_elem_move_*`); a copy of it follows the transfers rule
     (`d_elem_out_*`).
5. **The whole tuple.** It can be copied, implicitly or with `.copy()`,
   when every element can: `implicitCopy` and `violatedConstraint`
   otherwise (`d_copy_*`). It can be moved whatever it holds, a struct
   that cannot be moved itself included (`d_move_*`, `d_build_N`). A copy
   copies the elements first to last.
   - It dies whole after the last use of any part of it, first element to
     last (`e_*`), and an element does not die before the others.
   - `t[K] = v` replaces an element as a store into a list does: the old
     element stays alive until the store, even when nothing reads it
     again, and dies right before the new value is written: before the
     call that makes it, after what that call's operands read
     (`e_store_after_read`, `e_store_mk`, `e_store_self`,
     `e_store_other`). A field of a struct would have died after its last
     use.
   - An error raised while the literal is built destroys the elements
     already made, the last one first (`f_raise_owners`).
6. **Unpacking.** `var a, b = e` declares each name and `a, b = e`
   assigns to places; `(a, b)`, nested patterns, `_`, and
   `var a, b: Tuple[A, B] = e` work too (`c_new_*`, `c_set_*`), as does
   `for a, b in xs` (`c_for*`). A comma may follow the last name
   (`a_trailing_target`), except in a `for` without parentheses:
   `for a, b, in xs` is a syntax error.
   - **Errors.** With `var`, another count is `invalidType` ("cannot
     declare 'a' without a contextual type from its initializer",
     `c_new_fewer`, `c_new_more`, `c_for_wrong`), and a value that is not
     a tuple, a list and a struct included, is `typeMismatch`
     (`c_new_scalar`, `c_new_list`, `c_new_struct`). Without `var`, the
     right side is converted to the tuple type of the places, so both are
     `typeMismatch` (`c_set_fewer`, `c_set_scalar`), and a literal's
     elements are converted one by one (`a_set_ctx`). A name twice in one
     `var` is `duplicate` (`c_new_dup`). A target that is no place, a
     literal or what a call gives by value, is `immutablePlace`
     (`c_set_literal_target`, `c_set_call_target`, `tm_st*`).
   - **Order.** The indices of the places on the left are evaluated
     first, then the right side whole, then the stores run left to right
     (`f_unpack_index_dep`, `f_unpack_order`, `u_set_getter`). So
     `a, b = b, a` swaps (`c_swap`), a target named twice keeps the last
     value (`c_set_same`), and an error on the right side stores nothing
     (`f_unpack_raise`). An element of a list on the left is a reference
     in use while the right side runs (`u_set_grow`,
     `invalidatedReference`).
   - **Move or copy.** When the right side is a value, a call's result,
     `t^` or a literal, each element moves into its variable
     (`u_call_M`, `u_M_move`, `u_lit_M`). When it is a place, each
     element is copied, even at the last use of the tuple, which then
     dies (`u_T`, `u_list_elem`, `u_field_place`; `implicitCopy` in
     `u_M`).
   - **A literal of places is read as a place.** When every element of
     the literal on the right is itself a place, an index into a struct
     by a getter with a setter included, or a literal of places, the
     tuple is built by the usual copies and moves, its elements are then
     copied out, and the tuple dies. So `var a, b = (x, y)` copies `x`
     and `y` twice when they are used later (`w_places`), once when not
     (`u_lit_vars`), and `a, b = b, a` copies each once (`u_swap`). One
     element that is a value, a call, a sum, `1` or `y^`, anywhere in the
     literal, makes the whole a value, moved out (`w_place_call`,
     `w_place_int`, `w_place_move`, `w_nested_inner_call`), as does
     writing `Tuple[T, T](x, y)` (`w_ctor`).
   - **Names never read.** What a variable gets by a copy is not copied
     when nothing reads the variable, by the transfers rule
     (`u_discard_place`, `v_set_unpack_unread`); the type must still be
     copyable (`v_unpack_M_unread`). A value moved out that nothing reads
     dies as soon as it is stored, left to right. Only in `var a, b = e`,
     a variable that the program never names again, and `_`, wait until
     all are stored, and die then, left to right (`u_order_*`,
     `u_discard_*`).
   - **How often a value moves** shows only with a move initializer that
     prints (`um_*`). `var a, b = e` moves the whole tuple once, each
     element in turn; the `t^` on the right is that same move. An element
     whose name a later statement of the block reads itself is then in its
     variable. Any other moves once more at its turn, also one that is
     read only inside a nested block (the
     [iterators](../iterators/README.md), rule 3, say what counts), and
     dies there when nothing uses it. `_` drops its element at its turn
     without a move. An inner pattern moves its whole tuple
     again at its turn, then follows the same rule. `for var a, b in xs^`
     does the same.
   - `for a, b in xs` binds references to the two elements: nothing is
     copied and neither can change, even with `ref` (`u_for`,
     `c_for_mut`, `u_for_ref`). So does `for a, b in xs^`, whose names
     refer into the element that the loop then owns: neither can be
     assigned (`immutablePlace`, `y_move_set`) or moved out
     (`transferFromElement`, `y_move_take`), and the element dies whole
     after the last use of either (`y_move_order`, `y_move_one`).
     `for var a, b in xs` copies the elements, but not one that nothing
     reads (`u_for_var`, `y_array_var`), and `for var a, b in xs^` moves
     them out, each to die on its own (`y_var_order`, `y_var_take`,
     `y_var_set`). A loop over an array is the same (`y_array_*`).
     `ref a, b = e` also binds references (`c_ref_place`, `c_ref_value`).
     They only read, even when `e` can change, and so does the one of
     `var a, ref b = e` (`c_new_ref`, `syntax/rs_r2`, `syntax/as_tup_ref`).
   - **A nested literal of places** is built with the operands around it,
     once every call among them is done, while one that holds a value is
     built in its turn: in `f(a[0], (b[0], c[0]))` the copy of `a[0]`
     comes first, and in `f(a[0], (b[0], mk()))` last (`z_*`), by the rule of
     [argument-order](../argument-order/README.md).
7. **Operations.** `len`; `==`, `!=`, `<`, `<=`, `>` and `>=`, element by
   element from the first, between tuples of one type (`g_eq*`, `g_lt*`,
   `typeMismatch` otherwise). `x in t` looks at the elements of the
   type of `x` and is `violatedConstraint` when there is none (`g_in*`,
   `tm_in*`). `x` keeps the type that it has alone, and one whose type has
   no equality, `None` among them, is `typeMismatch` (`tn_l6`, `tn_l10`).
   The types are compared from the first element on. One of them that is a
   type parameter, met before the types agree, is `unprovenConstraint`, also for an
   `x` of such a type (`tp_q18`, `tq2` to `tq11`).
   `t.reverse()` and `t.concat(u)` take their tuples by value: one that is
   named again is copied, which needs an `ImplicitlyCopyable` one, and `t^`
   gives it away. Each element then moves once, in the order of the result
   (`g_reverse`, `g_concat`, `tm_rev*`, `tm_con*`). `print` writes
   `(1, True)`, `(7,)` and `()`, strings without quotes, when every
   element can be printed (`a_lit*`, `g_print_*`). A tuple has no `+`,
   no truth value and no iteration (`missingMethod`, `g_add`, `g_bool`,
   `c_for_tuple`).

## Tested by prediction

A generator wrote random functions of 4 to 10 statements over a struct
that prints its copies and death, tuples of two of them and `Optional`
values, and applied rules 4 to 6 here, those of `optional/` and the
settled ones to predict every printed line. The first runs found the
literal of places and the variables never named again. With both in the
rule, all 440 functions of those runs agree, and so did 360 new ones,
written after the last change to the rule. `r_mix_0` to `r_mix_9` are the
first ten programs of the new ones, eight functions each.

## Probes

`T` prints when it is made, copied (a copy adds 100 to its number) and
destroyed; `M` is the same but cannot be copied; `N` can be neither copied
nor moved.

- `a_*`: literals, types and conversions; `b_*`: indexing; `c_new_*`,
  `c_set_*`, `c_for*`: unpacking into new names, places and loops.
- `d_*`: building, copying and moving; `e_*`: deaths, stores, parameters
  and returns; `f_*`: the order of evaluation, and raising.
- `g_*`: operations and functions; `h_*`: two arguments, references.
- `u_*`: unpacking values with owners; `v_*`: what is never read;
  `w_*`: literals of places; `r_mix_*`: random programs.
- `y_*`: loops that unpack a transferred list, and arrays; `z_*`: nested
  literals among operands whose sources die there.
- `tm_*`, `tn_*`, `tp_*`: `reverse`, `concat`, `in`, indices, targets and tuples in generic code.
- `lp_*`: a call that returns a reference as a target in a pattern.
- `ci_*`: an index that is a call.
- `ol_*`: a literal given to the initializer of `Optional`.
- `tk_kw_*`: arguments of `Tuple[…](…)` by name, which it takes none of.
- `x_*`: small programs that mix the rules without unpacking, written with
  the first change to the model.

Not recorded, since the message has no class by design: an assignment to
a name never declared, `a, b = (1, 2)`
([PreludeNames](../../../docs/spec/MojoSpec/Check/PreludeNames.lean)).

## Status

The model has tuple types, literals, elements, comparisons, printing,
unpacking and the methods. It agrees on 724 of the 738 probes, all but the ones that
`behind.json` lists (nine of them `ol_*`, where the model converts the
elements of the literal), and on 2,200 more random functions, whose
output the rules here predict, and on 2,000 programs that mix tuples with
[Optional](../optional/README.md).
