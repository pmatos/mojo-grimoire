# Feature: default values of parameters

A feature of the rule loop (#1689)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)):
`def f(a: Int, b: String = "x")`, with any expression as the default. How
arguments and defaults are matched to parameters is the
[keywords](../keywords/README.md) feature (#1740), whose `df_*` probes are
about default values too, and a default is a constant as the
[comptime](../comptime/README.md) feature (#1814) describes it.

## Rule

This rule explains the recorded result of every probe in this folder. The
hypothesis was one sentence, and it held:

> A call that leaves out a parameter is the same call with that parameter
> passed by name, its value a `comptime` constant that is declared where the
> function is, with the default's expression.

It was tested on 180 random calls against the same calls written out with
the constants: all 180 print the same, deaths included. A sample is recorded
as `random_*`. The rest of this section is what the sentence implies, and
where the declaration itself is rejected.

1. **What a default may name.** What a constant at that place may:
   literals, constants and functions of the file, also those declared
   later (`ty_const*`, `ty_call*`), the function's own type and value
   parameters (`ty_tparam*`, `ge_param_and_arg`), `Self.k` and `Self.f()` of
   the struct (`ty_static`, `mi_selfcon`, `ge_struct_n`), a local `comptime`
   and a local function for a nested one (`nf_local_ct`), a conditional
   expression, a lambda or the name of a function (`ty_ternary`,
   `ty_lambda`, `ty_fn`). A constant of the struct needs its `Self.`
   (`mi_bare`, `ge_struct_bare_n`).

   It may not name what exists only at run time: another parameter, `self`
   or a local variable, even when the call gives that argument. Those have a
   message with no class (below). A *later* parameter is an unknown name
   (`ty_param_later`). It may not call a function that raises. A function
   whose default calls the function itself is a recursive reference
   (`ty_recur*`).

2. **Any type.** The probes have numbers, `String`, `Optional`, `List`,
   `Dict`, `Array`, `Tuple`, `DType` and structs (`ty_*`). The struct needs
   no trait: a value that can be neither copied nor moved works
   (`ty_nocopy*`). The expression converts to the parameter's type as an
   argument does, by an `@implicit` initializer too (`ty_struct_impl`), but
   when the program is compiled, so nothing that it prints appears. `256` for
   a `UInt8` is 0 (`ty_u8_over`).

   A type of the library that holds values works as well: a dictionary, a set, a
   variant, a static tuple, a vector, a counter, a deque, an `Error`, and an
   `Optional`, a list or a tuple of these (`lc_*_def`, `lc_*_var`). It is the
   same as a constant of that type at the top of the file (`lc_*_mat`), in a
   function (`lc_*_loc`), in a struct (`lc_*_fld`) and as an argument in brackets
   (`lc_*_par`). The running program uses such a constant without `materialize`
   only if its type copies implicitly (`lc_*_use`). `Dict`, `Set`, `Counter` and
   `Deque` never do, and an `Optional`, a list or a variant that holds one does
   not either. A variant, a static tuple or an `Optional` of numbers and strings
   does. A loop over a dictionary or a set made from a constant visits the
   entries in the order in which their keys were first stored (`lc_order_*`). A
   value of a struct inside such a constant is made like the constant itself: no
   initializer, copy or move prints, and its destructor does (`lo_*`).

3. **When it is checked.** Its names and its type are checked with the
   declaration, whether or not anything calls the function or leaves the
   argument out (`ty_bad_unused`), before the body and in the order of the
   text with the parameters' types (`er_order_*`). Its *value* is computed
   only for a call that uses it: an index out of range in a default is no
   error while each call gives the argument (`ty_oob`, `mi_unused_oob`), or
   when the call is after a `return` or in a function that nothing calls
   (`dd_ret`, `dd_uncalled_fn`). It is an error for a call that is merely
   never reached when the program runs, `if e(3) > 5: f()` or a loop over an
   empty range (below). In between are conditions that only the optimizer
   knows to be false: with `var k = 3` and `if k > 5: f()` the program builds
   at `-O3` and is rejected at `-O0`, for a default as for a constant passed,
   so these are not recorded.

4. **A new value for each call.** Each use makes the value anew. No
   initializer prints, and the destructor does (`de_*`). So a `var` parameter
   may change it or give it away, and the next call starts from the default
   again (`de_modify`, `de_mv_take`, `ty_list_var`). In the
   [order of an operation](../operand-order/README.md) it is made in step 2,
   with the constants, in the order of the parameters. So it is newer than
   every temporary among the arguments and dies before them: in
   `f(mk(1), d=mk(4))` with defaults for the second and third parameter the
   deaths are 3, 2, 4, 1 (`de_order5`). An argument that raises comes before
   it, so then it was never made (`de_raise_arg`). When the callee raises it
   dies like any temporary (`de_raise`).

5. **Conventions.** A read, `imm`, `var` or `deinit` parameter may have a
   default (`ty_imm`, `ty_deinit`). `mut`, `out`, `*xs` and `**k` may not. A
   `ref` parameter may be declared with one, and a call that gives the
   argument works (`rs_ref_given`), but a call that uses the default is a
   compiler bug (below). A parameter without a default may not follow one
   that has it, unless it is keyword-only or variadic (`er_mut_after`).
   Brackets before the arguments change nothing: `f[Int]()` uses the defaults of
   `f` (`br_*`).

6. **Where.** In functions, methods, static methods, `__init__`,
   `__getitem__`, `__setitem__`, `__call__`, `__next__`, nested functions
   and lambdas (`ex_*`, `nf_*`). `main` takes no parameters, with a default
   or not: `noMain` (`ty_main`, `ex_main_*`).
   - `S()` works when every parameter of an `__init__` has a default, and an
     `@implicit` initializer may have more parameters if they have defaults
     (`ex_implicit*`).
   - `s[]` calls a `__getitem__(self, i: Int = 7)`, and `s[1]` may leave out
     a second index. In `s[1] = v` the value goes to the last parameter and
     the defaults fill the indices before it (`ex_getitem*`, `ex_setitem*`).
   - A method called on what a subscript or a call gives leaves arguments out as any other
     does: `s[2].d(1)`. The value is made once, before the arguments (`gr_*`).
   - The methods of operators, `__bool__` and `__deinit__` have a fixed
     number of parameters, and a default does not add one (`ex_add`,
     `ex_iadd`).

7. **Traits.** A call through a type parameter uses the default in the
   trait, a direct call the one in the struct (`tr_both_str`, `tr_static`,
   `tr_init`). If only the trait has one, a direct call lacks an argument
   (`tr_len_direct`), and if only the struct has one, the generic call does
   (`tr_struct_only`). A method with one parameter more than the trait's does
   not implement it, default or not (`tr_extra*`, `tr_fewer`, `ex_len`). An
   inherited body and its defaults read the struct's constants, `Self.cc`
   (`sc_generic*`, `sc_tparam_const`).

   In a generic function, `X(3)` names the initializer that a trait of `X` asks for, and
   `X()` that of `Defaultable`. The call is checked once, against the trait's
   declaration, and the trait's default values fill what it leaves out, also inside a
   struct and in a body that the trait gives (`ti_*`, `ix_*`, `dm_*`). The struct's
   other initializers play no part (`ti_i`). One that the trait asks for with fewer
   parameters is not met by one with a default value more (`ti_j`, `dd_req`). A call that does not fit
   is `noMatchingInit` when `X` can also be copied or moved, and otherwise has the class of a call of
   one function (`ti_n` to `ti_q`, `ix_a` to `ix_i`).

   For a struct that is `Defaultable`, whose fields all have default
   values, and whose `__init__` has only parameters with defaults, `X()` in a
   generic function takes the initializer that the trait derives, and `S()`
   is ambiguous (`ex_defaultable`, `tr_dfl_direct`).

8. **Generic parameters.** The default of a parameter of type `X` is
   checked for each `X`: `x: X = X()`, `List[X] = []` (`ge_T`, `ge_list`).
   The arguments fix `X` first. Only when they do not does the default:
   `a: X = 5` alone gives `Int` (`ge_infer_def_int`, `mi_infer_type*`). A
   default `X()` cannot say what `X` is (`ge_noinfer`).

9. **Function values** keep the defaults of the function that they were made
   from, but the function's type still has all its parameters, so it does not
   convert to a type with fewer (`fv_*`). A function type cannot write a
   default.

   The value keeps its defaults when it is passed on or returned, for as long as the type
   written for it, if any, has the same parameters (`sv_*`). A `lambda` can be the
   default of a parameter that has a function type (`lf_*`).

10. **Overloads.** The number of defaults that a call uses does not count.
    `f(a)` beside `f(a, b=1)` makes `f(1)` ambiguous (`ov_fewer*`,
    `ov_none`, `ov_init`), and two functions that differ only in having a
    default are one signature (`ov_same`). A default that is used costs what
    a constant passed there costs, by the
    [overload rule](../variadic-overloads/README.md).

    A default stays with its method when an earlier one of the name has a false
    `where` or parameters in brackets (`dk_*`).
11. **Beside a copy or a move.** `Copyable` gives a struct `__init__(*, copy: Self)`. An
    initializer of its own with `copy: Self` and more parameters, all with default
    values, fits `S(copy=a)` as well, so the call is ambiguous (`cp_g`, `co_*`). The same
    holds for `move`, and there for every statement that moves a value: `var c = a^`,
    `b = a^` and `return a^` (`cp_e`, `mv_*`). `a.copy()` and a move in a generic function
    name the trait's initializer and are not ambiguous (`cp_a`, `mv_k`). A
    struct with a field of such a type is an error where it has no copy or move of its own
    (`hc_*`).

12. **Default values that name a type.** `b: X = 2.5` for a type parameter `X`
    counts only when no argument gives `X` (`it_*`). `n: T = .MAX` reads the member of the
    type `T` (`dm_*` of [member-types](../member-types/README.md)).

## Classes of the errors

These rejections have these classes in
[diagnostics.json](../../conformance/diagnostics.json). A syntax error of the
model is not recorded.

| Program | Compiler's message | Class |
| --- | --- | --- |
| `def f(a: Int, b: Int = a)`, also `self.n`, a local variable | cannot use a dynamic value in default argument | `valueAsType` (`er_dynamic_*`) |
| `def f(a: Int = g())` where `g` raises | cannot call raising function in default argument | `raisingCall` (`er_raising_*`) |
| `def f(mut a: Int = 1)`, `out`, `*a`, `**k` | '…' arguments must not have defaults | a syntax error |
| `def f(a: Int = 1, b: Int)` | required positional argument follows optional positional argument; change the ordering | a syntax error |
| `def f(a: Int = Int)` | cannot implicitly convert 'Int' type as a value to an instance of 'Int' | `typeMismatch` |
| a function value for a type with fewer parameters | cannot be converted from 'def f(a: Int, b: Int) thin -> Int' to 'def(Int) thin -> Int' | `typeMismatch` |

A default whose value cannot be computed, such as an index out of range,
gives `function instantiation failed`, which is `failedEvaluation`
([comptime](../comptime/README.md)).

A default for a field of a struct (`var n: Int = 3`) and `**k = …` are syntax
errors.

## Left out: likely compiler bugs

- **A call that uses the default of a `ref` parameter does nothing.** With
  `def f(ref a: Int = 1)`, the statement `f()` disappears: the body does not
  run, a `raise` in it does not happen, and `return f()` falls through, at
  `-O0` and `-O3`. By the rule it is the call with a constant, which works.
  Modular knows it (modular/modular#8011) and closed it as fixed on
  2026-12-18, after the pin, so it has no draft here. When the pin moves,
  probe it.
- **A default that reads `Self` in a trait's method, called directly.** With
  `def f(self, a: Int = Self.cc)` in a trait, inherited by `S`, `S().f()`
  is rejected with an error about invalid internal code, while the same call
  in a generic function works (`sc_generic`). Draft:
  `docs/conformance/compiler-bugs/issue-1689-trait-self-default.json`.

## Probe families

Names start with their family: `ty_` types and expressions, `rb_` and `rs_`
`ref` parameters, `de_` when a default lives and dies, `ex_` special methods,
`tr_` and `sc_` traits, `ge_` and `mi_` generic parameters and mixed cases,
`nf_` nested functions, `fv_` function values, `dd_` calls that are not
reached, `lc_` and `lo_` constants of library types, `ow_later*` calls that stand before the declaration in the file,
`er_` errors and their order, `ov_` overloads, `tn_` calls through a trait of a struct with several methods of the name, `gr_` methods of what a
subscript or a call gives, `random_` generated
calls.

## Status

The [model](../../../docs/decisions/semantics-default-values.md) follows the
rule. Two probes are left out because the
model's printer does not write them back as the same program: a `__deinit__`
with a second parameter that has a default, which is `arityMismatch`, and two
parameters of one name with defaults. [behind.json](behind.json) lists the
probes on which the model disagrees, by cause:

- the class of an error for a `lambda` (`lf_d`, #2501);
- a default value of an initializer that is made with an initializer of the same
  struct, which is `recursiveStruct` (`pp_init_default_*`, #2501);
- a call in the body of a struct with parameters, of a method with a `where` beside
  just one other of its name, also without a default (`dk_own_body_one_other`, #2501);
- `c: StringSlice[ImmutAnyOrigin] = "lit"` is an error, `tv_alone`, but the model accepts it after another
  parameter with a default value (`tv_after_other`, #2501).

`random_*` and two more generators gave 1,490 calls and programs that the model
runs as the compiler does.
