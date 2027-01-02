# Feature: a lambda as a default value

A part of [lambda-forms](../lambda-forms/README.md) (#2504):
`def f[F: def(Int) -> Int, //](v: Int, g: F = lambda a: a + 1)`.

## Rule B

This rule explains the recorded result of every probe in this folder.

`def f[F: def(A) -> R, //](v: A, g: F = lambda a: e)`.

1. **Its types** come from the declared type of the argument: a `thin` type, or the
   function type in the bound of `F`, also among other bounds, or in `Some[…]`
   (`ld_issue`, `ld_thin`, `ld_some`, `ld_and_bound`). It works for a parameter in brackets
   too (`ld_param_default*`), by name only, after `*xs`, in methods, in
   `__init__`, in traits and in nested functions (`ld_kwonly`,
   `ld_variadic_before`, `ld_method`, `ld_init`, `ld_static`, `ld_trait_method`,
   `ld_nested_def`), and with brackets of its own (`ld_generic_type_default`).
   It works for a parameter of a struct (`ld_struct_function_param`), for `__call__` and
   `__getitem__` (`ld_getitem`), in the head of a closure or another `lambda`
   (`ld_default_in_*`), and with arguments whose type is open (`lg_open_as_default_arg` in
   [lambda-forms-open](../lambda-forms-open/README.md)).
   - `F: AnyType` gives none: `invalidType` (`ld_anytype`). Neither does
     `Optional[def(A) thin -> R]` (`ld_default_optional_untyped`).
   - What else the type gives is as in
     [rule A, point 7](../lambda-forms/README.md): conventions, `raises E`, `abi(.c)`, and
     each type by itself (`ld_conv_*`, `ld_mut_default*`, `ld_raises_type`,
     `ld_abi_default`, `ld_partial_typed`).
   - It may stand in parentheses or in a conditional expression (`ld_parens`,
     `ld_conditional`).
2. **When the argument is left out, `F` is the type of the `lambda`.** Otherwise
   it is the type of what is given, and the default plays no part (`ld_given`,
   `ld_closure_given`). Two arguments of one type `F` each have a default of a type of its
   own, so leaving one out is `typeMismatch` (`ld_shared_f*`). Giving `F` in brackets
   and no argument is `typeMismatch` too, and `f[_]()` is fine
   (`ld_f_given_default`, `ld_explicit_open`). Two calls that use the default have the same
   `F` (`ld_same_type_twice`), which is `RegisterPassable` (`ld_type_of_default`).
   - A call through a trait uses the default of the trait, whatever the struct's method
     has, and a call of the method its own (`ld_overriding_impl`,
     `ld_impl_without_default`).
3. **It may use** the parameters in brackets, also one that comes after `F`
   (`ld_default_uses_later_param`) and those of the struct, and what is at the
   top level, declared later or in its own file (`ld_refers_*`,
   `ld_struct_param_default`, `ld_later_function`, `im_default`). It captures nothing: an
   argument, `self` included, is `valueAsType` (`ld_refers_arg`, `ld_self_ref`), a variable
   around a nested function is `notCaptured` (`ld_nested_captures`), and a list
   other than `{}` is `typeMismatch` (`ld_imm_list`, `ld_capture_all_default`).
4. **It is checked with the signature**, in the order of the text, before the types that
   follow it and before the body, whether or not `f` is called and whether or not
   the default is used (`ld_unused_bad`, `ld_nocall`, `ld_error_*`, `ld_two_errors_*`).
   In a method that is where any default value of a method is checked: after the bodies of all
   functions at the top level, and among its struct's methods in their order
   (`ld_method_*`, `ld_plain_method_then_main`).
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

## A name for a function type

With `comptime Fold = def(Int, Int) thin -> Int`, a `lambda` with no types takes them from `Fold` wherever
the type itself would give them: for a variable, a result, a default value, the element of a list
(`ld_named_thin_variable`, `ld_named_context_result`, `ld_named_thin_default_only`, `ld_named_context_list`), a bound
`F: Fold & Copyable` (`ld_named_context_and`, `ld_named_and_bound`), an argument of type `Fold` or bound `F: Fold`, and
the default of one. The compiler rejects the last three, and a name for `Fold & Copyable`, a compiler bug
([D-0042](../../../docs/conformance/decision-log-d0042.md), [programs](../../conformance/functions/lambda_d0042.cases.json)).

## Arguments

`append` and `insert` of a `List[def(Int, Int) thin -> Int]`, and the constructor of a struct or a list,
give the types as any call does (`ld_append`, `ld_insert`, `ld_list_argument`). A conditional value does not: with a
`lambda` that leaves out a type in a branch, it is `invalidType` as an argument, in parentheses or brackets, though a
declared variable gives the types (`ld_conditional_*`).

## Errors

| Error | The compiler's message | Class |
| --- | --- | --- |
| a default that uses an argument | cannot use a capturing lambda in type specification | `valueAsType` |
| the wrong number of arguments | cannot implicitly convert lambda expression to '…', expected 1 argument, found 2 | none, as in closures-types |
| another convention than the type's | …, argument 'a': expected 'mut' convention, found 'var' | none |
| `mut g: F = …` | 'mut' arguments must not have defaults | none |
| a typed `lambda` with no `abi(.c)` for a type that has it | cannot implicitly convert '…' value to '… abi("C") thin -> Int32' in default argument | none |

## Left out

A list of functions as a default value or a constant is a likely compiler bug
([record](../../../docs/conformance/compiler-bugs/issue-2504-functions-in-constant-list.json)):
the program crashes when it runs.

## Probes

`ld_*`. `ld_method_*` and `ld_two_errors_*` are about the order of errors. The random programs
`lg_rand_*` of [lambda-forms](../lambda-forms/README.md) use defaults too.

## Status

The model follows the rule. `behind.json` lists what it still gets wrong:

- `ld_getitem`, `ld_getitem_typed`: the brackets of `s[3]` call a method that leaves out a `lambda`. `s.__getitem__(3)` and
  a `lambda` that is given work (`ld_getitem_method`, `ld_getitem_given`). `ld_mut_param`: the body uses
  `x.__iadd__` of a number. Both under #2501.
- Another class, or an error that comes later than another one:
  `ld_nested_bad_order_second`, `ld_nested_captures`, `ld_self_ref`, under #2501.
  `ld_mut_arg_default` is a syntax error for the model too.
