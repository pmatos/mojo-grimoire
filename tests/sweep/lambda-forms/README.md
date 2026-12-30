# Feature: forms of lambdas, closures and function types

A feature of the rule loop (#2504)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): forms that
the manual uses and that [closures](../closures/README.md) and
[closures-types](../closures-types/README.md) leave out. It has four parts with one
rule each, in three folders:

- a `lambda` with parameters in brackets, and a `lambda` as a default value: here;
- a closure that changes a variable it captures by `var`:
  [lambda-forms-changes](../lambda-forms-changes/README.md);
- function types with parameters in brackets, with `where` and `else`:
  [lambda-forms-types](../lambda-forms-types/README.md).

The rules explain the recorded result of every probe in the three folders. What is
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
     `lg_in_list_literal`, `lg_as_field`, `lg_sort_by`, `lg_map_bound`) and is
     `unsupportedBoundMethod` when `f` is a variable (`lg_bound_from_var`,
     `lg_brackets_only`, `lg_return`).
4. **Captures** follow the rule of closures: by `imm` when there is no list, else what the
   list says (`lg_capture`, `lg_capture_mut`, `lg_mut_capture_twice`,
   `lg_empty_captures`, `lg_exclusivity`, `lg_capture_dies`). A parameter in the brackets
   is no capture, and hides an outer name (`lg_shadow`, `lg_capture_names_param`).
5. **`var f = lambda …` copies it.** A `lambda` that owns something that is not
   `ImplicitlyCopyable`, such as `{var xs^}` of a `List`, is `implicitCopy` in a
   `var`, an `Optional` or a list literal (`lg_capture_move`,
   `lg_move_list_plain`, `lg_move_list_optional`). It is fine called where it stands,
   as an argument, or in a `ref` (`lg_move_list_direct`,
   `lg_capture_move_passed`, `lg_move_list_ref`), and so is the same `def`
   (`lg_capture_move_def`). This holds with and without brackets, and no copy
   is seen to run.
6. **The body** is checked where the `lambda` stands, used or not
   (`lg_body_error_unused`, `lg_order_*`). A constant in a function is checked when it
   is first used, or at the end of the function, as any constant
   (`lg_order_constant_*`), and one at the top level in its place.
7. **Types left out.** Where a function type with brackets is expected, both the
   types in the brackets and those of the arguments may be left out,
   `lambda [n](x): x + n`, and come from that type by position
   (`lg_context_*`, `lg_passed_untyped`). The names, and whether one is given by name
   only, are free (`lg_context_value_names`, `lg_context_kw_missing`).
   - All or nothing: with `[T]` left open, `x: T` is `invalidType`
     (`lg_context_type_named`, `lg_context_arg_written*`).
   - As many as the type has, of its kinds and bounds, else `typeMismatch`
     (`lg_context_few`, `lg_context_no_brackets`, `lg_context_kind_misfit`,
     `lg_context_bound_misfit`). `Some[K]` for an argument does not fit a type with
     brackets (`lg_some_pass`).
   - The result's type comes from the expected type when it names one of the
     parameters (`lg_context_result`, `lg_result_context`).
   - With no such type, `invalidType` (`lg_untyped_no_context`, `lg_untyped_arg`).

## Rule B: a `lambda` as a default value

`def f[F: def(A) -> R, //](v: A, g: F = lambda a: e)`.

1. **Its types** come from the declared type of the argument: a `thin` type, or the
   function type in the bound of `F`, also among other bounds, or in `Some[…]`
   (`ld_issue`, `ld_thin`, `ld_some`, `ld_and_bound`). It works for a parameter in brackets
   too (`ld_param_default*`), by name only, after `*xs`, in methods, in
   `__init__`, in traits and in nested functions (`ld_kwonly`,
   `ld_variadic_before`, `ld_method`, `ld_init`, `ld_static`, `ld_trait_method`,
   `ld_nested_def`), and with brackets of its own (`ld_generic_type_default`).
   `F: AnyType` gives none: `invalidType` (`ld_anytype`).
2. **When the argument is left out, `F` is the type of the `lambda`.** Otherwise
   it is the type of what is given, and the default plays no part (`ld_given`,
   `ld_closure_given`). Two arguments of one type `F` each have a default of a type of its
   own, so leaving one out is `typeMismatch` (`ld_shared_f*`). Giving `F` in brackets
   and no argument is `typeMismatch` too, and `f[_]()` is fine
   (`ld_f_given_default`, `ld_explicit_open`).
3. **It may use** the parameters in brackets, also those of the struct, and what is at the
   top level, declared later or in its own file (`ld_refers_*`,
   `ld_struct_param_default`, `ld_later_function`, `im_default`). It captures nothing: an
   argument, `self` included, is `valueAsType` (`ld_refers_arg`, `ld_self_ref`), a variable
   around a nested function is `notCaptured` (`ld_nested_captures`), and a list
   other than `{}` is `typeMismatch` (`ld_imm_list`, `ld_capture_all_default`).
4. **It is checked with the signature**, in the order of the text, before the types that
   follow it and before the body, whether or not `f` is called and whether or not
   the default is used (`ld_unused_bad`, `ld_nocall`, `ld_error_*`).
   The result converts to `R` (`ld_convert_result_literal`).
   - A wrong number of arguments is an error there (`ld_bad_count`).
   - When all its types are written, they are compared with the bound of `F`
     only in a call that uses the default (`ld_bad_type`, `ld_bad_type_used`,
     `ld_bad_result_typed`).
5. **A named function** as the default fits a `thin` type and not `F`: `typeMismatch`
   (`ld_function_default*`). A constant fits both (`ld_constant_name*`,
   `ld_function_alias`, `ld_generic_constant*`).
6. The default is made anew for each call and its body runs when `g` is called
   (`ld_default_calls_global`, `ld_order`).

### A name for a function type gives no types in a call

With `comptime Fold = def(Int, Int) thin -> Int`, a `lambda` with no types is
accepted for a variable, a result, a default value or the element of a list of type `Fold`
(`ld_named_thin_variable`, `ld_named_context_result`,
`ld_named_thin_default_only`, `ld_named_context_list`), but not as an argument of
type `Fold` or bound `F: Fold`, nor as the default of an argument of bound `F: Fold`
(`ld_named_thin_call`, `ld_named_context_append`, `ld_named_bound_call`,
`ld_named_bound_default_only`). `F: Fold & Copyable` gives them again
(`ld_named_context_and`, `ld_named_and_bound`), unless that is behind a name too
(`ld_named_context_and_names`). A `lambda` with its types is always accepted. This is
a likely compiler bug
([record](../../../docs/conformance/compiler-bugs/issue-2504-named-function-type.json)).

## Errors

| Error | The compiler's message | Class |
| --- | --- | --- |
| a default that uses an argument | cannot use a capturing lambda in type specification | `valueAsType` |
| `x: T` where `[T]` is left open | reference to value 'T' with an unspecified type | `invalidType` |
| too few or too many in the brackets | … cannot be converted from lambda expression to 'F', expected at most 2 compile-time parameters, found 1 | `typeMismatch` |
| another kind or bound | … function must declare compile-time parameter 'n' | `typeMismatch` |
| the wrong number of arguments | cannot implicitly convert lambda expression to '…', expected 1 argument, found 2; … from lambda expression to 'F', expected 1 argument, found 2 | none, as in closures-types |

## Left out

Each of these is a likely compiler bug with a record:

- A `lambda` with no `-> R` whose result names a parameter of its brackets,
  `lambda [T: K](x: T): x`
  ([record](../../../docs/conformance/compiler-bugs/issue-2504-lambda-result.json)):
  the compiler makes invalid code, or rejects every call. With the result written,
  or taken from the context, it works.
- A list of functions as a default value or a constant
  ([record](../../../docs/conformance/compiler-bugs/issue-2504-functions-in-constant-list.json)):
  the program crashes when it runs.

## Forms the parser rejects

A syntax error has no class, so these are in `tests/parse/lambda_forms.cases.json`:
a `where` on a `lambda` or in its brackets, brackets after the arguments or twice,
`raises` or a list before the brackets, `thin` in a `lambda`, and the wrong
forms of a function type.

## Probes

`lg_*` rule A, `ld_*` rule B, `im_*` several files, for all parts, `sy_*` two odd
forms that parse.

## Status

Steps 1 to 3 of the loop are done. `behind.json` lists what the model at the base of
this branch gets wrong, nearly all because it does not parse the form.
