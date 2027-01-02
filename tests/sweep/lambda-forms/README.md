# Feature: forms of lambdas, closures and function types

A feature of the rule loop (#2504)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): forms that
the manual uses and that [closures](../closures/README.md) and
[closures-types](../closures-types/README.md) leave out. It has five parts with one
rule each, in five folders:

- a `lambda` with parameters in brackets: here;
- a `lambda` as a default value: [lambda-forms-defaults](../lambda-forms-defaults/README.md);
- a closure that changes a variable it captures by `var`:
  [lambda-forms-changes](../lambda-forms-changes/README.md);
- function types with parameters in brackets, with `where` and `else`:
  [lambda-forms-types](../lambda-forms-types/README.md);
- arguments whose type is left open, `List[_]` or `Some[K]`, in a function type and in a
  `lambda`: [lambda-forms-open](../lambda-forms-open/README.md).

The rules explain the recorded result of every probe in the five folders. What is
said there of a `lambda`, a closure or a generic function in general is not repeated.

## Rule A: a `lambda` with brackets

`lambda [P](args) raises {captures} -> R: e` is the generic closure that
`def f[P](args) raises {captures} -> R: return e` declares, as a value.

1. **The brackets** take all that those of a function take: types and values,
   defaults, `*`, `//`, `*Ts: K` and `*ns: Int`, a later one that depends on an
   earlier one (`lg_two_params`, `lg_default_param`, `lg_kw_param`,
   `lg_infer_marker`, `lg_variadic_ts`, `lg_variadic_ints`, `lg_mixed_kinds`,
   `lg_infer_from_dependent`). `[]` is allowed (`lg_empty_brackets`), and so is
   `Some[K]` as the type of an argument (`lg_some*`).
   They come first, right after `lambda`, and there is no `where` (Forms the parser
   rejects, below).
2. **A call** infers them, or takes them by position or name, as for any function,
   with the same errors (`lg_issue`, `lg_keywords`, `lg_no_param_given`, `lg_too_many`,
   `lg_bad_keyword`, `lg_bad_param_value`, `lg_misfit_bound`,
   `lg_infer_marker_given`, `lg_two_same_type_misfit`).
   The `lambda` may be called where it stands (`lg_direct*`).
3. **What it is.** With no captures it is a plain generic function, and may be a
   constant: in a function, at the top level, in a struct, in another file, or with
   parameters of the constant's own (`lg_toplevel`, `lg_struct_const`,
   `lg_struct_type_param`, `lg_family_generic`, `im_generic_lambda`). With
   captures it cannot (`lg_capture_comptime`: `valueAsType`). In a `var` it is a
   closure even with no captures, with a type of its own, so a second `lambda` does not
   fit there (`lg_reassign`, `lg_ternary`).
   - `f[3]` with no call is a value when `f` is a constant (`lg_bound_thin`,
     `lg_in_list_literal`, `lg_as_field`, `lg_sort_by`, `lg_map_bound`,
     `lg_returned_constant`) or a nested `def` with no capture list
     (`lg_to_thin_var_from_def`). It is `unsupportedBoundMethod` when `f` is a variable
     (`lg_bound_from_var`, `lg_brackets_only`, `lg_return`) and also when it is the
     `lambda` itself, `(lambda [n: Int](x: Int): …)[3]` (`lg_to_thin_var_direct`,
     `lg_direct_brackets_only`, `lg_returned_lambda_direct`), but not where that is given
     in brackets (`lg_thin_param`).
   - `f[1, _]` is a constant with the brackets that are left (`lg_partial_bind*`), and
     `f[1]` with one missing is `arityMismatch` (`lg_partial_missing`).
   - A constant with open brackets does not fit a `var` or a conditional expression:
     `arityMismatch`. With all of them given it does (`lg_constant_in_var`,
     `lg_conditional_constants`, `lg_conditional_bound`).
4. **Captures** follow the rule of closures: by `imm` when there is no list, else what the
   list says (`lg_capture`, `lg_capture_mut`, `lg_mut_capture_twice`,
   `lg_empty_captures`, `lg_exclusivity`, `lg_capture_dies`). A parameter in the brackets
   is no capture, and hides an outer name (`lg_shadow`, `lg_capture_names_param`).
5. **A `lambda` is a new value, which moves where a value is taken**: in a `var`, for a `var`
   argument, in a field, an `Optional` or a list literal. The compiler copies it there, so for it
   one that owns something not `ImplicitlyCopyable`, such as `{var xs^}` of a `List`, is `implicitCopy`,
   a compiler bug ([D-0039](../../../docs/conformance/decision-log-d0039.md), [programs](../../conformance/functions/lambda_d0039.cases.json)).
   A `^` after it does nothing more, `var f = (lambda {var xs^}: len(xs))^` (`lg_owner_*_tail*`,
   `lg_plain_list_var_arg_tail`). It is fine called where it stands, as a read, `mut` or `ref`
   argument, in a `ref`, or thrown away (`lg_move_list_direct`,
   `lg_capture_move_passed`, `lg_owner_mut_arg`, `lg_owner_ref_arg`,
   `lg_move_list_ref`, `lg_owner_discard`), and so is the same `def`
   (`lg_capture_move_def`, `lg_def_list_var_arg`). This holds with and without brackets,
   and when the copy is allowed none is seen to run (`lg_var_arg_string_copies`).
6. **The body** is checked where the `lambda` stands, used or not
   (`lg_body_error_unused`, `lg_order_*`). A constant in a function is checked when it
   is first used, or at the end of the function, as any constant
   (`lg_order_constant_*`), and one at the top level in its place. It may stand in a branch or a loop that returns
   (`lg_ret_*`). The body is an expression and never an assignment: `f = lambda (): x = e` stores `e` into the `lambda`,
   which is `immutablePlace`, as `3 = e` is. With `=` an error of `e` comes first, with `+=` it does not, and the
   `lambda` is not read (`lg_target_*`). Inside a call or brackets the `=` is an error of the syntax.
7. **Types left out.** Where a function type with brackets is expected, each type in the
   brackets and of the arguments may be left out by itself,
   `lambda [n](x): x + n`, and comes from that type by position
   (`lg_context_*`, `lg_passed_untyped`, `lg_partial_*`). The names, and whether one is
   given by name only, are free (`lg_context_value_names`, `lg_context_kw_missing`).
   - A type that is written may not use a parameter that is left open: with `[T]`, `x: T`
     is `invalidType` (`lg_context_type_named`, `lg_context_arg_written*`), and `x: Int` is
     fine (`lg_partial_type_open_int_written`). It must be the type's own:
     `typeMismatch` (`lg_context_wrong_*`).
   - The convention comes from the type too, `mut` and `var` included
     (`lg_conv_plain_mut`, `lg_conv_bracket_bare`). A written `imm` fits a `mut`
     (`lg_conv_imm_for_mut`), and any other difference is an error with no class
     (`lg_conv_other`, `lg_conv_mut_for_plain`).
   - `*xs` and `*n` are written if and only if the type has them, an error with no class
     otherwise (`lg_variadic_*`, `lg_param_star_*`).
   - `raises` comes from the type. Written where the type has none it is an error with
     no class, and a body that raises there is `raisingCall` (`lg_raises_left_out`,
     `lg_raises_not_allowed`, `lg_raises_written_not_allowed`).
   - As many as the type has, of its kinds and bounds, else `typeMismatch`
     (`lg_context_few`, `lg_context_no_brackets`, `lg_context_kind_misfit`,
     `lg_context_bound_misfit`). `Some[K]` for an argument does not fit a type with
     brackets (`lg_some_pass`).
   - The result converts to that of the type, when the type gives it
     (`lg_context_result`, `lg_result_context`, `lg_result_converts`). When that is a
     parameter of the call not known yet, `-> R` must be written (`lg_open_result*`).
     One that is written must be the same (`lg_result_written_other`).
   - Overloads are told apart by the number of arguments (`lg_overload_set`), then by the other arguments, as if the
     `lambda` were not there, conversions and the number of brackets included, default values not. When these fit several that would give the
     `lambda` other types, or another result, the call is `ambiguousCall`, also if its body fits only one, and when that is said only by
     `raises` it is not. A `lambda` with its types written chooses itself. The same holds for a method and an initializer (`lg_over_*`).
   - Each `lambda` has the types of its own parameter, also when another argument has the same text (`lg_twice_*`).
   - A constant that names a function, or is a `lambda`, gives the types as the function does, in a call with or without
     brackets, and so do a constant of a struct and a parameter `f` in brackets (`lg_named_*`, `lg_in_lambda`).
   - With no such type, `invalidType` (`lg_untyped_no_context`, `lg_untyped_arg`). A type with another number of
     arguments, or no function type, is `typeMismatch` where the `lambda` is an argument, and an overload that
     takes as many is chosen (`lg_unfit_*`).

## Errors

| Error | The compiler's message | Class |
| --- | --- | --- |
| `x: T` where `[T]` is left open | reference to value 'T' with an unspecified type | `invalidType` |
| too few or too many in the brackets | … cannot be converted from lambda expression to 'F', expected at most 2 compile-time parameters, found 1 | `typeMismatch` |
| another kind or bound | … function must declare compile-time parameter 'n' | `typeMismatch` |
| the wrong number of arguments | … from lambda expression to 'F', expected 1 argument, found 2 | none, as in closures-types |
| another convention | …, argument 'x': expected 'mut' convention, found 'var' | none |
| `*` missing or too many | …, argument 'xs' must be variadic; compile-time parameter 'n' must not be variadic | none |
| `raises` that the type lacks | …, function must not be 'raises' | none |
| a result type left out that nothing gives | …, it depends on an unresolved parameter 'R' | none |

## Left out

A `lambda` with no `-> R` whose result names a parameter of its brackets, `lambda [T: K](x: T): x`: the
compiler makes invalid code, or rejects every call, a compiler bug ([D-0040](../../../docs/conformance/decision-log-d0040.md),
[programs](../../conformance/functions/lambda_d0040.cases.json)). For the model it has the type of its body, as if it were written.
With the result written, or taken from the context, it works for both.

A `lambda` with brackets and no `-> R` whose brackets are given where it stands,
`(lambda [n: Int](a: Int): a + n)[3](4)`: the compiler calls it "not subscriptable", a likely compiler bug
([record](../../../docs/conformance/compiler-bugs/issue-2504-lambda-called-in-place.json)). With `-> Int`, with the
`lambda` in a variable or a constant first, or with a default value for `n` and no brackets, it
works (`lg_direct_bracket*`).

## Forms the parser rejects

A syntax error has no class, so these are in `tests/parse/lambda_forms.cases.json`:
a `where` on a `lambda` or in its brackets, brackets after the arguments or twice,
`raises` or a list before the brackets, `thin` in a `lambda`, and the wrong
forms of a function type.

## Probes

`lg_*` rule A, `im_*` several files, for all parts, `sy_*` two odd forms that parse.

`lg_rand_*` are random functions with a default `lambda` and random `lambda`s with brackets,
called with positions, names, defaults and captures. Their output was predicted from
rules A and B before they ran: 40 of 40 programs agree, and 16 are recorded.

`lg_mix_*` are generated programs that combine the parts of the feature with each other and with
structs, traits, loops and texts, kept because the model once got them wrong. `lg_branch_*` and
`lg_loop_changes_var` read or change what a closure with brackets holds inside a
`comptime if` or a loop. `fw_argument_in_clause*`, `fw_claimed_*` and `lg_init_*` check three rules that the
probes of the model's mistakes suggested: a clause of a function type names no argument, only a
bound forgets the clause of a function without brackets, and an initializer that a `lambda` does not fit
is `noMatchingInit`, though the `lambda` has no types.
`fa_*` give a function type for a type parameter, `Box[def(Int) -> Int]`: one that is not `thin` is a trait and
no type, which is `typeMismatch` after the errors of the names in it, also in a `List`, an `Optional` or a `Dict`. The type of a field is `invalidType` then.

## Status

All five steps of the loop are done for most of the rules A to E. `behind.json` here and in the four other
directories lists what the model still gets wrong, and the status of each directory says why.
Here that is eight probes. Five, `lg_direct_bracket*`, are the last bug under "Left out" (#177).
`fa_len_trait` and `fa_values_trait` write a list of a trait inside an expression,
`len(List[Copyable]())`, which the model accepts, or rejects for its values, as it did before
this feature. `lg_target_returned` has another first error than that of the syntax. The other three wait under #2501.
