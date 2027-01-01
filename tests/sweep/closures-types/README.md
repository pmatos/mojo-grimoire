# Feature: closures: forms, names and types

The second folder of the feature [closures](../closures/README.md) (#937),
which has the summary of the rule and its points 3 to 8, on captures and
lifetimes.

## Rule

1. **Nested functions.**
   - A `def` in a function with no capture list, or with `{}`, is a plain
     function, of a `thin` type. It can be overloaded, given to a variable
     and to a `thin` type, and may call the plain functions made before it
     (`de_overload`, `ty_t1`, `th_*`, `de_calls_thin`). Its name cannot be
     assigned to, `immutablePlace`, and `f^` is `transferFromElement`
     (`de_assign_thin`, `de_assign_itself`, `th_reassign`, `th_xfer`).
     Using a local variable of the function around it, a closure
     included, is an error with no class yet (`cl_no_list*`,
     `de_plain_calls_closure`).
   - With a capture list, even one that captures nothing, it is a closure,
     held in a variable of its name. It cannot be overloaded
     (`de_closure_overload`), it can be given a new value of its own type
     (`val_reassign_self`, `val_reassign_var`), and it is not `thin`
     (`ann_thin_imm_nothing`).
   - The name is known after the `def`, to the end of the block. The body
     cannot call itself, and no function can call one made later
     (`de_recursive*`, `sc_mutual`, `de_use_before`, `de_out_of_block`,
     `lam_recursive`).
   - Two nested functions with one name and one signature are `duplicate`
     anywhere in the function around them, in separate blocks too
     (`de_same_signature`, `de_later_same_signature`,
     `de_inner_same_signature`). Two closures with a capture list are, whatever
     their signatures: a function around them may hold only one of each name
     (`rd_*`). The error stands at the second `def`, after those of its capture
     list and before those of its body. In an inner block, a plain function with
     another signature hides the outer one whole (`de_inner_overload`), as a
     nested one hides a top-level function (`sc_overload_top*`,
     `de_shadows_top`).
   - The body has its own scope: a variable, a parameter or a loop
     variable may have the name of a variable outside, unless the body has
     used that one before or the list names it, which is `duplicate`
     (`de_local_shadows`, `de_param_shadows`, `de_q30` to `de_q32`,
     `sc_shadow_*`, `de_local_like_capture`, `eo_cap_param_same`).
     `break` cannot leave it (`de_q38`, `de_q39`). It is checked even if it
     is never called (`sc_unused_bad_body`, `de_q43`, `de_q44`), and after
     a `return` (`sc_dead_def`).
   - A nested function takes the decorators of a function at the top level, with
     or without a capture list, and by the same rules
     ([small-forms](../small-forms/README.md)): `@always_inline`,
     `@no_inline`, `@inline(.always)`, `@deprecated("text")`, `@export` and
     `@doc_hidden` change nothing here, while `@staticmethod`, `@implicit` and
     two levels of inlining are errors (`dn_*`). The errors of
     the decorators that the language knows come with the signature, and an unknown one
     where the body is checked. Nothing else in a function can have a decorator.
   - A nested function may have its own parameters in brackets, with
     captures (`ge_nested_*`). A nested `struct` is a syntax error
     (`de_struct_inside` in `tests/parse`).
2. **The capture list** stands after `raises` and before `->`. Its entries
   are `imm x`, `mut x`, `ref x`, `var x`, `var x^`, `x` (as `imm x`,
   beside any default too), `x^` (as `var x^`), and at most one default,
   `imm`, `mut`, `ref`, `var` or `var^`, at any place
   (`cl_bare_*`, `de_s7`, `de_s10`). It can name a local variable, a
   parameter, `self`, a `ref` name, a loop variable, the name of an
   `except` and a closure (`sc_*`, `me_self_imm`, `cl_mut_closure`), but no
   function, type or part of a variable (`cl_function*`, `cl_name_*`,
   `cl_top_function`, `cl_field`, `cl_self_field`, `cl_elem`,
   `cl_expression`). It cannot name one twice (`cl_dup_*`), or one that is
   not known yet (`cl_unknown`, `de_capture_*`). Their classes are
   below.
   `mut` needs a variable that can be changed here, `var x^` one that can
   be moved from: not an element that a loop borrows, a read parameter, or
   what an outer closure captured `imm` (`sc_loop_*`, `sc_nested_*`),
   nor through a `ref` name or a `mut` capture (`sc_ref_elem_move`,
   `sc_nested_move_from_mut`).
9. **Types.**
   - Each closure has a type of its own. Two `def`s with the same signature
     and captures differ: they do not fit one list or one conditional
     expression, and one cannot be assigned to the other (`ty_two_defs`,
     `val_list_two`, `val_ternary`, `vt_assign_other_def`), but copies of
     one do (`ty_same_def`, `val_list`, `vt_assign_same_def`). Two plain
     functions of one type fit a conditional expression, and also a list if
     their parameters have the same names and defaults (`th_ternary`, `th_list`;
     [variadics](../variadics/README.md), rule 16). A generic function with one type parameter
     for two closures needs the same `def` (`ge_same_bound`).
   - `def(A) -> R` without `thin` is a **trait**: it stands as a bound,
     `[F: def(A) -> R]`, with others, `& Copyable`, and not as the type of
     a variable or a parameter (`ann_trait*`, `de_a15`, `pa_*`, `vt_*_bound`): no value
     converts to it and a call of it is `typeMismatch`, whatever `A` and `R` are, after what is
     wrong with `A` and `R` themselves (`fp_*`). A function with such a parameter that nothing
     calls, also in its own body, is accepted (`fp_alone`), which the model rejects (#2501).
   - In such a type a parameter may be a generic type without its brackets, at any depth: it is not what
     is wrong with `def(List) -> Int`. A result may not, `invalidType`, and neither may a parameter without a
     name follow one with a name, which is found before all else (`ft_*`). As the type of a field it is
     `invalidType` too, after what is wrong with a type in it (`gf_*`), and before the error of a field that cannot be destroyed (`ft_field_no_deinit`, #2501).
     A closure, a plain function and a struct that declares it conform, and
     a struct that only has the right `__call__` does not (`ge_struct_*`,
     `pa_p6`, `pa_p8`). Neither does a variable that holds a function, nor two
     different functions for one parameter (`fb_s_*`, `fb_r_two*` of
     [typed-errors](../typed-errors/README.md)).
   - A function conforms when it has as many parameters, those with a
     default included, the same result type with no conversion, and the same
     parameter types; names matter only for a parameter that one of the
     two takes by its name alone (`fk_*`). It may leave out a `raises` of
     the bound, not add one. A read parameter fits where the bound has
     `mut` or `var`; otherwise the conventions must be the same, and a
     `ref` parameter fits nowhere (`cv_*`, `ar_extra`, `ar_default`,
     `ar_less`, `rs_*`, `res_*`, `ty_t7` to `ty_t10`). The types are the same
     however they are written, also those of the library (`lt_tuple` to
     `lt_other`).
   - A conditional expression of two functions, a parameter in brackets of a
     function type and an overloaded static method do not conform
     (`lt_ternary`, `lt_parameter`, `lt_static_overloaded`).
   - A call through the bound follows the names, the markers and the default
     values that the bound writes, not those of the function
     (`fk_names_swapped`, `fk_default_other`, `fk_struct_field`).
   - A closure has no `==`, `+` or truth value and cannot be printed
     (`val_*`). Calls take defaults and keywords as any function does
     (`ar_call_*`).
   - Which closures are trivial: `vm_TYPE_CONV_x` and
     `vt_*_used_after_move`.
10. **`lambda`** is an expression with the same value:
    `lambda (a: A) raises {list} -> R: e`. All but `e` may be left out,
    and the parentheses too when no type is written (`lam_forms`,
    `lam_no_parens_arg`).
    - With no list it captures what it uses by `imm`, and is a plain
      function if that is nothing. `{}` captures nothing, and `{imm}` makes
      a closure even so (`lam_infer_cap`, `lam_free_none`,
      `lam_empty_list`, `lam_imm_nothing`, `lam_explicit_*`, `pa_p18`,
      `pa_p19`).
    - The types of its parameters may be left out only where a function
      type or a bound is expected (`th_arg_lambda`, `ann_lambda_infer`,
      `lam_infer_*`, `lam_untyped`, `de_a10`). The type of a variable or a
      constant gives them only when it is `thin` (`lt_*`). Without such a type, the
      result's type is that of the body (`lam_infer_result`, `lam_type_mismatch`).
    - One that writes all its types, those of its parameters and `-> R`, stands by
      itself, also for what it raises. Any other takes what it leaves out from
      the type that is expected (`lu_*`): the type and the convention of a parameter;
      the result, to which the value of the body converts, so `lambda (x): 1` gives an
      `Optional[Int]` or `1.0` where that is the result; and `raises`,
      with its error type. A value does not fit where the result is `None` or
      a reference.
    - Each parameter in brackets that a left-out type names must be known when the
      call comes to the lambda (`lt_lambda*`, `lu_*`). Its brackets tell it, or the type
      of the receiver, `Self.T`, or what stands before the lambda in the order of the
      *parameters*: an argument, a default value, or a function by its own bound. A vector tells its number
      of elements too, for `n: SIMDLength` (`lu_simd_*`). Otherwise
      the call is rejected: "it depends on an unresolved parameter 'U'", but an
      error of an argument before the lambda comes first (`lu_empty`, `lu_argument_wrong`). An
      error type that is not known is `Never`, so a body that raises is
      `typeMismatch` (`lu_error_open*`).
    - If the name has several declarations, the call takes the one that the
      lambda and the other arguments fit, and is `ambiguousCall` when several do
      (`lu_overloads*`).
    - One that captures nothing can be a constant, `comptime add = lambda (x: Int)
      -> Int: x + 1`, which code of compile time may call too. One that captures a
      variable cannot (`lc_*`).
    - The body is one expression, which takes in a whole conditional
      (`lam_prec`, `lam_stmt_body`). A body that raises needs `raises`
      (`lam_raises*`, `de_q59`, `de_q60`).
11. **The order of errors** (`eo_*`). A nested `def` is checked where it
    stands, before the statements after it: first a name defined twice,
    then the capture list, entry by entry, with an implicit copy and a
    `mut` of what cannot change, then the types of the signature, then the
    body in the order of its text. A variable that the list lacks is
    reported at its use in the body.
    Errors found late, such as `uninitializedUse` and a missing return,
    come after all of these: first in the closures, the last one made
    first, then in the functions and methods, and then in nested plain
    functions, both in the order of the text (`eo_late_*`).

## Errors of captures

The classes are in
[conformance-classes-closures.md](../../../docs/decisions/conformance-classes-closures.md).
Two of these messages have no class: that of `read x`, and that of a `lambda` with
the wrong number of parameters. `var x^` of a
type that cannot move is `arityMismatch`, because the compiler reports the move
initializer's missing argument (`mk_nomove`).

| Error | The compiler's message | Probe |
| --- | --- | --- |
| a variable that no entry and no default captures | Could not infer capture convention of the captured value x | `cl_missing`, `cl_no_list` |
| an unknown name in the list | reference to an unknown value: y | `cl_unknown` |
| a variable named twice | duplicate capture of 'x'; remove the duplicate entry | `cl_dup_same` |
| two defaults | default capture convention was already specified; remove the duplicate | `cl_default_twice` |
| a function or a type in the list | 'f' does not name a capturable value | `cl_function` |
| an expression in the list | capture lists expect references to variables | `cl_expression` |
| `mut` of what cannot change | Cannot capture p by mut because it could be immutable | `eo_mutro_alone` |
| `mut` of an `Int` read parameter | register passible value 'a' can not be captured by 'mut'. Do you mean 'imm' | `ca_mut_read_param` |
| `ref` of an `Int` read parameter | register passible value 'x' can not be captured by 'ref'. Do you mean 'imm' | `bv_*` |
| `var x^` of what cannot change | Cannot capturex by move because the value is read only | `sc_loop_elem_move` |
| `var x^` through a reference | cannot consume indirect references to values | `sc_ref_elem_move` |
| `imm x^` or `mut x^` | '^' requires 'var' convention; write 'var x^' to move a capture | `cl_imm_caret` |
| `read x` | 'read' was removed; use 'imm' | `de_a17` |
| an entry followed by something else, such as `deinit x`, `x: Int` or `x = 3` | expected ',' or '}' in capture list | `cl_deinit`, `cl_typed`, `cx_*` |
| a function that calls itself | recursive references to nested functions are not supported; define 'f' at file scope | `de_recursive` |
| `raises` and a reference as the result, in a closure or in a function given for a trait `def(…) raises -> …` | cannot implicitly convert 'Int' value to 'ref[x] Int' in return value | `ra_kd_*`, `ra_kb_*` |
| a `lambda` whose parameter types are not known | lambda is not fully typed, add missing type annotations on arguments and parameters | `lam_untyped` |
| a `lambda` with a list where a `thin` type is expected | cannot implicitly convert lambda with captures to a thin function | `lam_imm_nothing` |
| a `lambda` with the wrong number of parameters | value passed to 'f' cannot be converted from lambda | `lam_infer_few` |

## Forms the parser rejects

A syntax error has no class, so these are not recorded here.

| Form | The compiler's message |
| --- | --- |
| `def f() -> Int {imm}:` | expected ':' in function definition |
| `def f() {imm} raises:` | expected ':' in function definition |
| `def h() {imm}:` at the top level, or on a method | expected ':' in function definition |
| `def f() {^x}:` | expected a capture convention (like 'mut' or 'var') |
| a `struct` in a function | struct inside a function not supported here |
| a decorator before a variable or a statement | 'var' statement in function body does not support decorators; remove the decorator |
| `def f() {mut x} -> ref Int:` | 'ref' result requires an origin specifier |
| `def ap(f: some def()):` | expected ')' in argument list |

## Status

See [closures](../closures/README.md#status). Of the 1,174 probes here, the
model agrees with 1,145. The others are in this folder's `behind.json`. Those of a
`lambda` without types (#2501) need two things that the model lacks: the choice among several
declarations by such an argument (`lu_overloads*`), and, in a program with
compile-time code, a type parameter told by a conversion, `T` by `3` for an
`Optional[T]` (`lu_converted`, `lu_nested_list`, `da_converted_optional` of
[comptime-params](../comptime-params/README.md)). A function given to an initializer tells no parameter of
the struct, `Box(g)` for `f: F` with `F: def() -> Self.T` (`lt_init_*`, #2501). In three more a parameter of a `lambda` has the
name of a type of numbers, such as `lambda Int: Int + 1` (`ln_*`). Three,
`inferred_*`, give a closure for `F: def(mut T) -> None` where `T` is inferred from a value of
type `Optional`, `Dict` or `Tuple`; the same with a `List` works (`inferred_list`).
