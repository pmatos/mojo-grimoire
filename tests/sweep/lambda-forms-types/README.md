# Feature: function types with parameters

The third part of [lambda-forms](../lambda-forms/README.md) (#2504): `def[w: Int](Int) -> Int`
as a bound, a `thin` one as the type of a parameter, and `where` on it. Function types without
brackets are the rule of [closures-types](../closures-types/README.md) (9), and `where` on
a function that of [comptime-params](../comptime-params/README.md). Arguments whose type is open, `Some[K]` or
`List[_]`, are in [lambda-forms-open](../lambda-forms-open/README.md).

## Rule C: brackets

This rule explains the recorded result of every probe in this folder.

1. **Two kinds.** `def[P](A) -> R` is a trait: a bound of `F`, with others,
   `F: Copyable & def[…](…) -> R`, or in `Some[…]`. `def[P](A) thin -> R` is a type, and may only be
   the type of a parameter in brackets (`fp_issue`, `fp_some`, `fp_and_first`,
   `fp_thin_param`). As the type of a variable, a field or an element it is `arityMismatch`,
   and as that of an argument an error with no class (`fp_thin_var`, `fp_list_with_value`,
   `fp_thin_arg`).
   - The others go before the function type: `def() -> R & Copyable` reads
     `R & Copyable` as the result (`fp_bound_and`).
   - Either may have a name, with parameters of its own, in a struct or a function
     (`fp_named_*`). A thin one is also a bound, `[K: Kernel]` (`fw_bound_docs`).
   - A trait is accepted as the type of a variable that gets no value, and of an argument of a
     function that is not called; no value fits it (`fp_trait_*`, `fp_var_named_*`).
2. **A name may be left out**, `def[Int](Int)`; such a parameter is given by position
   only (`fp_noname*`). The compiler rejects two with no name as `duplicate`, a compiler bug
   ([D-0044](../../../docs/conformance/decision-log-d0044.md), [programs](../../conformance/functions/lambda_d0044.cases.json)).
3. **What fits.** A function, a nested `def`, a closure, a `lambda`, a static method, a
   method named by its type, `A.mul`, with `self` as its first argument, or a
   struct that declares the trait (`fp_closure*`, `fp_static_method`,
   `fp_method_as_value`, `fp_method_of_generic_struct`, `fp_callable_struct*`), when
   - its brackets have the same number of parameters, of the same kinds, types and
     bounds, in the same order. A wider or a narrower bound does not do, nor `Int` for
     `SIMDLength` (`fp_bound_*`, `fp_length_named`, `fp_count_misfit`, `fp_value_misfit`). Bounds are
     compared as sets with what they imply, and a later type may depend on an earlier
     parameter (`fp_bound_same_other_order`, `fp_bound_implied*`, `fp_dependent*`);
   - the rest fits by the rule for types without brackets, results compared after
     arithmetic, `w + 1` and `1 + w` (`fp_result_computed`, `fp_mut*`, `fp_raises*`,
     `fp_var_from_read`).
   Names, defaults, `*` and `//` are free, also when a parameter `F` is given on
   (`fp_pass_on_*`). But where a function type is itself a bound or the type of a parameter in the
   brackets, its own names count: `def[G: def(a: Int) -> Int](G)` and
   `def[G: def(b: Int) -> Int](G)` differ (`fp_function_bound_*` and `fp_nested_*` in
   [lambda-forms-open](../lambda-forms-open/README.md)).
   The same holds for a method that implements a trait's: `F: def[w: Int](Int) -> Int` and
   `F: def[z: Int](Int) -> Int` are `traitConformance`, while the name `F` is free
   (`fp_impl_*`). A generic function does not fit a type
   without brackets, nor the reverse: `typeMismatch` (`fp_mismatch_none`,
   `fp_thin_generic_for_plain`). `k[5]` makes a plain one (`fp_extra_params_unneeded`,
   `fp_mixed_plain_and_bracket_bound`).
   - A bound written as a `comptime` name is what the name stands for (`fp_bound_named_in_type`), and a parameter that
     is itself a function fits one of the same type (`fp_function_param*`). The compiler rejects the first where the
     function writes the name, and the second for a type that is not `thin`: compiler bugs
     ([D-0041](../../../docs/conformance/decision-log-d0041.md), [programs](../../conformance/functions/lambda_d0041.cases.json); [D-0043](../../../docs/conformance/decision-log-d0043.md), [programs](../../conformance/functions/lambda_d0043.cases.json)).
   - A `thin` type given for a bound: a constant or a parameter in brackets with such a declared type is `typeMismatch`, as a
     variable of that type is, and it fits another `thin` type (`fp_thin_*for_*`).
   - An overloaded function never fits: for a bound `ambiguousCall` when its versions have
     brackets of one shape and `typeMismatch` when they differ, and for a `thin` type
     `typeMismatch` (`fp_overload*`, `fp_method_unbound_overloaded`). The functions
     that take them may be overloaded by their function types (`fp_overload_by_*`).
   - `k if c else j` of two functions with brackets is `arityMismatch` as an argument
     (`fp_conditional_fn`), and a method of a value, `a.mul`, is `typeMismatch`
     (`fp_bound_method_value`).
   - Origins are parameters too: `def[o: Origin](ref[o] String)` (`fp_origin_param`,
     `fp_pointer_origin`).
4. **A call follows the type**: its names, defaults, markers and order
   (`fp_swap_names`, `fp_default_in_type`, `fp_default_in_fn`, `fp_defaults_of_function_kept`,
   `fp_star_marker`, `fp_slash_marker*`), and infers from the arguments (`fp_two_types`,
   `fp_partial_infer`). `SIMD[d, w]` gives a `SIMDLength` and not an `Int` (`fp_simd*`).
   A value for the brackets that is not constant is `valueAsType`.
   The type is that of the parameter which the declaration writes. In `app(c, c)` the parameters `F` and `G` are
   the type of one closure, and each call still follows its own bound, also through a copy, a field, an element or a
   capture. This holds for bounds without brackets too (`fp_two_*`), and in a method for the parameters of the struct
   (`fp_field_*`). A variable is known by its declaration, not by its name: two in different blocks
   have each the bound of its own value, and so has the result of a call, `pick(g)(10)`, `p.pick(g)(10)` (`fp_place_*`).
   A constant of a `thin` type is called as this type says as well, its claims and its `raises` too, and fits
   no bound (`fp_const_*`). A function that does not fit the type is `typeMismatch` where the constant is declared.
   The type stays with the function: in a parameter of a struct, `Self.g[n=2](x=3)`, under a new name, `comptime h = f`,
   and in what brackets leave of it. These are for the parameters of the type, as for those of a generic declaration:
   `f[2]` gives the first and takes the default values of the type for the others, one with none is `arityMismatch`, and
   `_`, `...` and the names of the type work. Given for another parameter, it has the type of that one (`fp_held_*`, `fp_part_*`).
   A `thin` type without brackets says the names, the markers and the default values of a call too (`fp_plain_*`).
   The arguments run in the order in which the call writes them, whatever the order of the parameters (`fp_order_*`).
   A constant or a parameter of a struct that is a function is called through a value too, `s.g(3)` (`fp_member_*`, `fp_plain_member_*`).
5. **`f[2]` with no call** is a value for a `thin` `f`, and `unsupportedBoundMethod` for a
   bound (`fp_thin_bound_value`, `fp_bound_value`).
6. The copy of the function is made for each value used, with its own errors
   (`fp_comptime_if`, `fp_never_used`, `fp_inst_error`).

## Rule D: `where`

`def[P](A) thin -> R where c else "text"`, only on a `thin` type.

1. **Forms.** Several clauses, `and`, `or`, `(c, "text")` and `else "text"`, as on a function. The
   text must be a literal, and one clause has one text (`fw_two`, `fw_message*`).
   `where w` of an `Int` is accepted (`fw_int_condition_*`).
2. **Each use `f[0]` proves the clauses**, as for a function: `violatedConstraint` when one
   is false, `unprovenConstraint` when it is not known, unless a clause of the caller, a
   `comptime if` or a `comptime assert` says it (`fw_not_proved`, `fw_proved_*`,
   `fw_assert_proved`, `fw_loop_*`, `fw_first_error`). It comes before the errors of the
   arguments and of the value given for `f` (`fw_first_error`, `fw_two_errors_*`). A default value in the
   brackets is judged only when it is used (`fw_default_*`). The clause of the type counts, not that of the
   function, whose text is not used (`fw_message_kept`).
3. **A function fits when each clause of its own follows from those of the type**, by
   comparing them after the usual rewriting, with the parameters matched by position:
   the same one, flipped, `w >= 1` for `w > 0`, a part of an `and`, `True`
   (`fw_flipped`, `fw_ge_one`, `fw_two_clauses_function`, `fw_arith_same`,
   `fw_not_equal`, `fw_or_*`, `fw_equal_types`). The bounds of the type count as clauses,
   for `conforms_to(T, K)`, and a clause is no bound (`fw_clause_implied_*`,
   `fw_type_bound_and_clause`). Arithmetic is not used: `w > 8` or `w == 2` does not give `w > 0`
   (`fw_fn_more`, `fw_equal_proves`, `fw_or_type`, `fw_arith_moved`). Else `typeMismatch`.
   A function with no clause fits every type (`fw_fn_less`).
   A function with a `where` and no brackets is a value as any other is where its clause holds, also by a clause of the
   function around it (`fw_plain_true_*`). Where it does not, it fits no `thin` type, and a call through a variable
   that holds it is `violatedConstraint` (`fw_plain_false_*`).
   The body of a `lambda` knows nothing of the clauses of the type: `lambda [w](x): need[w](x)`
   is `unprovenConstraint` when `need` asks for `w > 0` (`fw_lambda_*body_needs`).
4. **A parameter `f: K` given on for a `J`** is the same test: the clauses of `K` must follow from
   those of `J`, so a stricter `J` is fine and a looser one is not
   (`fw_passed_on_*`, `fw_stricter_inline`, `fw_looser_inline`).
5. **A clause belongs to the innermost function type**: `-> def() thin -> R where c` constrains the
   result, and `-> (def() thin -> R) where c` the declaration (`fw_result_*`,
   `fw_inner_of_two`). With no brackets, the type's clause speaks of the parameters around
   it and is proved when the function is called (`fw_no_params*`, `fw_result_called_*`,
   `fw_var_with_where`).
6. **A bound has no clause, so a function fits it when its own clauses are true** (`fw_nonthin_plain_claimed`). The
   compiler takes every function and forgets its clauses, so that `f[0]` runs a function that asks for `w > 0`, a compiler
   bug ([D-0038](../../../docs/conformance/decision-log-d0038.md), [programs](../../conformance/functions/lambda_d0038.cases.json)).

7. **Only names name something.** The words of a text, `else "use with n > 0"`, those of a default value and the
   name of a parameter in the brackets or of an argument, also when a declaration has the same name, do not
   (`fw_word_*`). A type that uses the struct whose parameter it bounds is `recursiveStruct`
   (`fw_word_needs_itself*`).
8. **The claim after `where` may stand on the next line**, for a type, a function, a struct and a constant, if that line
   is deeper than the statement (`fw_line_*`). On any other line it is an error.

## Errors with no class

They are compared by the fact of the rejection only, as in
[function-references](../function-references/README.md).

| Error | The compiler's message |
| --- | --- |
| a `thin` type with brackets as the type of an argument | parametric functions must not be used as arguments; pass as a parameter instead |
| `where` on a type that is not `thin` | trailing constraints are only supported for thin functions |
| a text that is no literal | the message in a 'where' clause must be a string literal |
| two texts | a 'where' clause takes at most one message: prefer 'where condition else "message"' |
| a parameter with no name after `*`, or one with a name before it | unnamed parameter must be positional-only; unnamed parameter cannot follow named parameter |

The first four are found where the declaration is checked, after the errors of the
declarations before it, and before a syntax error on a later line (`fw_order_*`).

## Left out

A bound that forgets the clause `conforms_to(T, K)`, called with a type that does
not conform, fails with an internal message, where the compiler accepts it
([record](../../../docs/conformance/compiler-bugs/issue-2504-dropped-where.json)). The other
bugs have records too:
[names](../../../docs/conformance/compiler-bugs/issue-2504-named-bound.json),
[function parameters](../../../docs/conformance/compiler-bugs/issue-2504-function-parameter.json),
[no name twice](../../../docs/conformance/compiler-bugs/issue-2504-unnamed-parameters.json).
A result that is a reference is the bug of
[#937](../../../docs/conformance/compiler-bugs/issue-937-reference-result.json).

## Probes

`fp_*` rule C, `fw_*` rule D. `fw_rand_*` are random pairs of a type and a function with
clauses over two parameters. Whether each pair fits was predicted by point 3 before
it ran: 40 of 40 programs agree, and 16 are recorded.

## Status

The model follows the rule. `behind.json` lists what it still gets wrong:

- A value of such a type outside brackets, under #2501: `fp_list_*`, `fp_var_named_given_thin`, `fw_runtime`,
  `fw_result_not_called`, `fw_var_with_where`. For the last two a `where` that does not hold is an error only at the
  call, and the model says so where the type stands.
- A function with no brackets and a `where` that does not hold, called through a variable, `fw_plain_false_call`: another
  class, under #2501.
- An argument whose type is a function type that is not `thin`, `fp_trait_param_plain`: an error only where it is called, under #2501.
- What `main` gets wrong without such types too (#2501): a `ref` name of a value in registers whose type is a parameter
  (`fp_two_ref_names`, `fp_place_ref`), a struct that declares a function type which no other declaration writes (`fp_two_callable_struct`),
  and `k if c else j` of two functions with brackets as a constant (`fp_const_conditional`).
  Then `h = k[2]` of a function with two parameters: where the second has no default value the class is another one
  (`fp_part_untyped_rest_name`, `fp_held_two_rest_*name`), and where it has one, `h[](3)` is rejected (`fp_part_untyped_default_empty`,
  `fp_held_two_default_rest_empty`). Of plain function types: `var h = f` forgets the names and the default values of the type of `f`
  (`fp_plain_value_used`), a default value in it may only be a literal (`fp_plain_default_name`), and a parameter of a struct with such a type
  is not found through a value, `s.g(3)`, unless the program has a function type with brackets (`fp_plain_member_param`).
- Arguments by name in another order than that of the parameters, for a function that takes them by position only, are
  outside the subset when one of them is more than a literal or a variable (`fp_order_*positional_only`), as they are for a closure on `main`.
- A constant of such a type that names an overloaded function is `ambiguousCall`, for the use of the name, where the compiler
  says `typeMismatch` (`fp_held_const_overloads_ty`).
- Another first error: `fw_first_error*`, `fp_two_result_and_trait`, `fw_order_nonthin_syntax`, under #2501, and
  `fp_default_for_bound_is_a_type`, which the model accepts.
- `fw_message_*` and `fw_order_message_syntax` are syntax errors for the model too, which this folder cannot say.
