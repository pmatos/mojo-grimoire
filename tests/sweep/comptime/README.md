# Feature: compile-time code

A feature of the rule loop (#1814)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): the
constants that `comptime` declares, how they are computed, and what a use of
one in run-time code does. Three folders beside this one hold the rest:

- [comptime-params](../comptime-params/README.md): value parameters such as
  `n: Int`, when two of them are the same, and `where`.
- [comptime-if](../comptime-if/README.md): `comptime if`, `comptime for` and
  `comptime assert`.
- [generic-structs](../generic-structs/README.md): structs with parameters.

It combines with settled rules: deaths
([destruction](../destruction/README.md), #1592), copies and moves
([transfers](../transfers/README.md), #1594), the steps of an operation
([operand-order](../operand-order/README.md), #1582), literal types
([literal-types](../literal-types/README.md), #1598) and generic functions
([traits](../traits/README.md), #1333). What a name declared with `comptime`
refers to belongs to #1597.

## Rule

This rule explains the recorded result of every probe in the four folders.

**In one sentence: compile-time code does what the same code would do at run
time, and the results are written into the program as values.** A constant is
a value, a function with parameters is one ordinary function for each set of
values it is used with, and `comptime if` keeps one branch. The differences
are in what is checked when, and are the points below. 850 random programs,
each compared with the same program written with run-time code only, support
the sentence: the last 450 were made after the rule was final, and all
behaved alike. The `random_*` probes of `comptime-if/` and
`generic-structs/` are drawn from the same generators.

### Constants

1. **What may be one.** `comptime N = e` and `comptime N: T = e` declare the
   value of `e`, at the top level, in a struct, a trait or a block. A string
   alone on the next line is its docstring (`const_docstring`).
   - `e` may be a value of any type, a struct that cannot be copied or moved
     included (`use_nonmov*`), and also a type, a function, a function type,
     a trait or a combination of traits (`const_type*`, `decl_alias_*`).
   - With no `T`, a literal keeps its literal type, so `comptime N = 4` fits
     a `UInt8` and a `Float64` (`const_lit_to_u8`), is exact at any size
     (`const_lit_big*`) and `7 / 2` is 3.5 (`const_int_div`). An operator on
     literals gives a literal (`lit_lit_*`). A declared type, a call or a
     ternary gives the ordinary type, and an `Int` does not convert to
     `UInt8` (`const_typed_int_u8`, `lit_lit_ternary`, `lit_lit_min`).
     `[1, 2, 3]` is an `Array[Int, 3]` unless `T` says `List[Int]`
     (`const_list`, `const_list_typed_index`, `lit_list_type`).
     A vector, a `StaticTuple` and a `Variant` may be constants, parameters and parts of
     other constants (`vc_*`). A text that is known at compile time is a
     `StaticString`, and stays one as a field, an argument or a result (`ss_*`).
   - `comptime a, b = 1, 2` declares two (`const_multi*`). `comptime (a, (b, _)) = e`
     takes a tuple apart, at the top level and in a block, but not in a struct, and
     has no type after the pattern. `comptime _ = e` declares nothing, though `e` is
     checked, and `_` cannot be read. A value that is no tuple, or one of
     another length, is `typeMismatch`, and a tuple that holds a type is
     `noMatchingInit`. A use of one part computes the whole tuple (`up_*`, `uq_*`).
   - Only a trait may leave out the value (`const_no_value`).
2. **With parameters**, `comptime Twice[n: Int] = n * 2` declares one
   constant for each `n` (`decl_param_alias*`), and `P[3, _]` leaves a
   parameter open (`decl_partial*`). It may not name itself, whatever the
   arguments are, though a function that it calls may (`pa_rec*` in
   [open-types](../open-types/README.md)). One in a block is the same, and sees
   the constants and parameters around it; it may not name a variable, and an error
   in it is found though nothing uses it (`lp_*`). Without its brackets it is no
   value, so `print(Twice)` is `notPrintable` (`decl_param_alias_bare`,
   `cw_noparam`).
3. **In a struct or a trait**, a constant is read as `Self.k`, `S.k` or
   `s.k`; the bare name is rejected (`decl_bare`, `decl_by_name`,
   `decl_self_val`). The order of declaration does not matter, and a cycle
   is `recursive` in the message (`decl_order_decl`, `decl_cycle`). A trait
   states a constant that each struct must have, may give it a default, and
   its functions and its generic callers read it (`decl_trait_*`). A struct
   that lacks it, or whose value has another type, does not conform
   (`decl_trait_req_missing`, `decl_trait_req_type`).
4. **A constant is a value, not a place.** It cannot be assigned, changed or
   passed `mut` (`const_aug`, `const_mut_arg`, `use_assign_*`,
   `use_mut_method`), bound with `ref` (`const_ref`, `use_ref_field`) or
   moved from (`const_transfer`, `use_transfer`).

   A constant with parameters may have claims, which stand after its type:
   `comptime M[a: Int]: Int where a > 0 = a` (`cw_*`, `w_const_*`). They are
   checked before the type and the value (`w_const_order*`), hold in its value,
   and are asked for where it is used, by
   [the rule for functions](../comptime-params/README.md#claims-where-and-conforms_to):
   `M[0]` is `violatedConstraint`, and in generic code the claim must be proved.

### Computing a constant

5. **The initializer is checked where it stands**, used or not
   (`eval_file_unused_bad`, `decl_member_unused_bad`). It may use constants,
   parameters and types. It may not use a variable, a run-time parameter or a
   field of `self`, even one whose value is plain: `cannot use a dynamic
   value` (`const_param_in`, `const_expr_var`, `dyn_*`). A constant of the
   *type* of a variable is fine: `p.k`, `p.n` (`dyn_member`,
   `dyn_self_param`). It may not call a function that raises, not even
   inside `try` (`eval_raises`, `reach_raise_in_try`); a function that
   catches the error inside is fine (`eval_raises_caught`).
6. **It is computed by running it**, with the arithmetic, copies and deaths
   of run-time code: `Int` wraps, division by zero gives 0
   (`eval_overflow`, `eval_div0`, `const_div_zero_*`, `lit_int_*`), loops,
   recursion, lists, strings and dictionaries work (`eval_fn_*`,
   `eval_list_*`, `eval_string_*`, `eval_dict`). A left shift by a count
   that is negative, or not less than the width of the type, gives 0, and
   a right shift by one cannot be computed (an integer `/` by zero neither, but `//` and
   `%` give 0: `zd_*`; nor a square root of a float that is negative, infinite or NaN: `rt_*`); a literal shifted either way by a
   negative count is 0 (`sh_*`). Two differences: what it
   prints is not output of the program (`eval_print*`, `eval_loud*`), and
   where the run-time code would stop the program, such as at an index out of
   range or at `value()` of an empty `Optional`, the program is rejected
   (`eval_oob`, `eval_abort`, `reach_opt_none_value`). The program is also
   rejected where that code reaches what surrounds a run: a C function
   (`run_c_*`), a file, the input, the arguments, a variable of the
   environment, the clock or `exit` (`run_sys_*`). No `try` catches this
   (`run_c_try`, `run_sys_open`), and code that does not reach it is fine
   (`run_c_branch_not_taken`, `run_c_short`). Printing reaches nothing, not
   even to `stderr`, but `flush=True` does where it runs (`run_sys_flush`, `run_flush_*`). A function that
   the program declares may have `abi("C")` (`run_c_own_abi`), and one may be
   called through its value (`run_fn_*`). The rule is the same for a default
   value, which only a call that leaves the argument out computes
   (`run_c_default*`). One that fails makes the constant fail whose code
   leaves the argument out, even in a branch that does not run (`run_d_*`).
7. **It is computed only when needed**, that is, when code that is reached
   (point 10) uses the value. So a constant that would fail is accepted while
   nothing reached uses it, at the top level or in a function that runs
   (`eval_oob_unused`, `eval_file_unused_*`, `reach_const_unused_bad`,
   `reach_unused_eval_*`), also when its only use is in code that is not
   reached (`reach_const_dead_use`, `reach_const_file_dead_use`).

   The length of an array is such a value wherever its type stands, and
   may be computed there, `Array[Int, 1 + 2]` (`al_n_*`). A variable of the run
   is `valueAsType` in it (`al_n_dynamic`).

### Using a constant at run time

8. **A use makes a fresh value.** It has the constant's fields, and no
   constructor or copy constructor runs for it, but its destructor does, as
   for a temporary or for the variable that it becomes (`use_loud_uses`,
   `eval_loud`).
   - The use is implicit only for a type that copies implicitly. For any
     other, every use of the whole value, an index, `len`, `for`, `==`, `in`
     or a method call included, is rejected: `cannot materialize`
     (`const_list*`, `use_method_*`, `use_list_*`, `use_ret_noncopy`), also in a
     comprehension, for an array, and in a function that nothing calls (`lc_*`).
     `materialize[N]()` makes the value for any type (`const_list_mat`,
     `use_nonmov_mat`), and so does nothing else: an expression that is
     itself computed at compile time, `comptime (len(N))`, needs no value of
     `N` (`const_list_len_ct`, `use_list_in_ct`).
   - `comptime (e)` is a constant without a name, and follows the same
     points (`const_expr_*`, `use_ct_paren_*`).
   - A field of a constant is a constant: `N.x` makes only the field, so it
     works when `N` cannot be copied, and no destructor of `N` runs
     (`eval_struct_movable`, `use_field_*`, `made_int*`, `made_prt`).
     A method call on `N` makes the whole of `N`.
     After that use, a write through a pointer works as in any program (`cu_w*`).
   - An operator on a value of a struct runs its method, also for `0 * V(3)` (`cu_z*`).
     A literal without a type has no methods, `cast` among them (`cu_c1`).
   - A value in brackets is the call of the initializer chosen, with every argument in its
     place, converted, and the defaults. So `V(1)`, `V(1, 0)` and `V(1, b=0)` are one value
     where `b` is `0` by default, and `V(b=2, a=1)` is `V(1, 2)`; the calls of two
     initializers never are (`cu_d*`, `fw_*`, `kw_*`). An integer literal that becomes a
     float is another value than a float literal: `V(2)` is not `V(2.0)` (`cv_*`). So in a
     signature too, also before `V` is declared; a default that is a call is no number there (`sg_*`).
     `None` and `Int.MAX` are one value as a default and written; `Optional()` is not `None` (`dw_*`).
   - A subscript of a constant is one of its value, with several indices or
     a keyword too: `N[at=i]`, `N[i, 2]` (`ks_*`). Its getter is looked for
     before `N` is made, so a value that has none is `notAList` even where it
     could not be copied (`ks_no_getter*`, `ks_list_two`). Brackets after a
     function that takes no parameters are an error (`ks_function*`).
9. **An implicit use is made last.** In a call, the arguments that are calls
   are evaluated first, from left to right, and the constants are made just
   before the call. The temporaries die after it in the reverse order, so
   the constants first, the last one first, then the results of calls, the
   last one first: `f(N, g(5))` runs `g`, then `f`, then destroys `N`, then
   the result of `g` (`made_At`, `made_tA`, `made_AtBt`, `made_ABtt`). The
   same holds for operators, methods, calls of values (`mc_*`, `kv_*`), through
   traits (`vt_*`) and with names, subscripts and nested calls (`made_add*`, `made_eq*`, `made_method_*`, `made_sub*`,
   `made_kw*`, `made_nest*`). `materialize[N]()` and `N.copy()` are calls,
   and a conditional expression is evaluated at its own place (`made_mat`,
   `made_mat_second`, `made_cp`, `made_tern*`). The types first choose
   among several declarations of a name (`mo_*`).

### Which code is reached

10. Errors that only appear once values are known (a failed `comptime
    assert`, a constant that cannot be computed, a constant index out of
    range) are reported only for code that is **reached**: `main`, and each
    function, method or destructor that reached code calls, once for each set
    of parameter values (`reach_uncalled`, `reach_called*`,
    `reach_method_*`, `reach_deinit*`).
    - A call in a branch that a run-time condition skips is reached, as is
      the body of a `for` over an empty range (`reach_for_zero`).
    - Not reached: a branch of `comptime if` that is not chosen, the body of
      a `comptime for` with no iterations, the branch or the loop of an
      `if` or `while` whose condition is known to be false, and what follows
      a `return` or a `raise` in every case (`reach_ctif_false`,
      `reach_ctfor_zero`, `reach_if_*false`, `reach_while_false`,
      `reach_after_*`). A function that only an unused constant holds is
      not reached (`reach_fnval_ct`).
    - After a `return` in the *chosen* branch of a `comptime if` on a
      parameter, calls are not reached (`reach_after_return_ctif_true`,
      `reach_ret_recursion`, `reach_late_print_bad`). But a `comptime assert`,
      the conditions of `comptime if` and the range of a `comptime for` still are
      (`reach_ret_assert`, `reach_ret_ctif`, `reach_late_ctfor`), those in the blocks
      of a plain `if`, `for`, `while` or `try` included (`reach_late_*_assert`), but not
      in those of a `comptime for`. So are the constants written there, `comptime (e)` and
      the arguments of parameters (`reach_ret_const`, `reach_late_print_*`,
      `reach_late_call_*`), but not one that the program discards (`reach_late_discard`,
      `reach_late_call_int`). With `else:` around the rest, none of this is.
    - **An argument for a struct's parameter that cannot be computed** is an error only
      where code that is reached reads the parameter: `P[bad()](3)` is a value like
      any other (`reach_unread_ctor`, `reach_unread_arg`, `reach_unread_read*`). A type of the library reads its own, and
      `List[P[bad()]]` those of its elements (`reach_unread_list*`,
      `reach_unread_optional`, `reach_unread_arr`).
11. **The first error.** A constant with an error of its own gives that error also where a condition
    or a type needs its value (`order1_*`). In `T if c else U` as a type, a name that `c` lacks comes before
    an arm that is no type (`c_order_4` in [type-places](../type-places/README.md)). All errors of checking come before any of this kind,
    in every function of the file (`reach_order_flow_other_fn`). Among these,
    a function's own errors come before those of the functions it calls, in
    the order of the text (`reach_order_two_asserts`,
    `reach_order_call_then_own`, `reach_order_ctif_*`). Then come its
    callees, *the last call first*, each with its own callees before the
    next (`reach_order_calls`, `reach_order_depth`, `reach_order_args`,
    `reach_order_lifo`, `reach_order_three`). A constant index that is negative, or
    outside its array or tuple, is such an error of the function that it stands in (`index1_*`, `index2_*`,
    `index3_*`, `reach_order_index2`), but an index of a number is not (`index3_a3` to `index3_a5`).

The rule says nothing about three cases in which the compiler's own
optimization levels differ, as #331 leaves the order of such errors undefined.
Their probes have no recorded result:

- a failing constant given to a variable, or as a parameter, that is never
  read: accepted at `-O3` and rejected at `-O0` (`reach_unused_eval_var`,
  `reach_unused_eval_param`), also after the `return` of a chosen branch
  (`reach_late_var*`, `reach_late_call_eff2`), and where it is an argument of a
  function or of a type whose methods run (`reach_unread_fun*`, `reach_unread_method`);
- a function taken as a value that is never used: `-O0` reaches it
  (`reach_fnval`);
- a constant index out of range before a failing `comptime assert` or a call that reaches one, or after
  the `return` of a chosen branch (`reach_order_index`,
  `reach_order_index_own`, `reach_ret_index`).

`comptime _[a: Int] = e` in a block declares nothing, and `a` is no name in `e`, whose error comes first
(`up_us_param`, `discard1_*`). Without one the declaration is a syntax error.

## Left out

- **Programs that the compiler does not finish.** A constant that loops for
  ever hangs it. A function that calls itself with a new parameter value,
  bounded only by a run-time condition, as in `f[n + 1](x - 1)` under
  `if x > 0`, needs a copy for every value: the compiler stops with "the
  Mojo compiler ran out of memory". By points 6 and 10 of the rule neither
  has a result, so the model may stop on them in any way.
- `Int32.MIN / -1` at compile time ends outside the subset (`zd_least`, #2501).
- Compile-time `match` (#1810), closures as parameters (#937), what vectors do
  (#1813), pointers in constants and reflection.

## Probes

`NAME.cases.json` lists the programs, and `NAME.template` what they share.

- `const_`, `lit_`: constants and their types; `eval_`: how one is computed;
  `decl_`: constants of structs and traits, with parameters, and the forms of
  a public program, Lojok; `dyn_`: what is no constant.
- `use_`: a constant used at run time. `made_`: when it is made and dies.
  There `A` and `B` stand for constants, `t` for the result of a call, `v`
  for a variable and `x` for an element of a list, in the order of the text.
  `lc_`: loops over a constant list.
- `up_`, `uq_`: patterns of constants. `lp_`: constants with parameters in a block.
  `sh_`: shifts by any count. `il_`: `comptime` statements within a line.
- `ks_`: a subscript of a constant, and of a variable of the same type.
- `cu_`: constants of structs in use, found by generated programs with complex numbers (#2507).
  `cf_`: constants whose computation fails.
- `reach_`: which code is reached, and the first error; `reach_late_`: after a
  `return` in a chosen branch; `reach_unread_`: parameters that nothing reads.
- `al_n_`: computed lengths of arrays.
- `run_c_`, `run_sys_`: C functions and other surroundings of a run at compile
  time. `run_fn_`: calls of function values there. `run_d_`: default values
  that fail.

## Errors with no class

Four kinds of message have no class, since each is about a form that the
language does not have. The others have theirs in
[the classes](../../../docs/decisions/conformance-classes-comptime.md).

| Message | Probes |
|---|---|
| only traits may contain a comptime member without an initializer | `const_no_value` |
| expected '…' after '…' | `const_expr_noparen`, `constants_*` |
| '…' constants inside structs must be declared separately | `constants_prose_up_struct*` |
| cannot destructure into list patterns yet | `constants_prose_up_bracket` |

They are errors of syntax, so the programs are in `tests/parse/comptime.cases.json`
and, the `constants_*`, in `tests/parse/constants.cases.json`, with the line of the error.

Four programs with a claim on a constant are left out, as their message has no
class: a claim in brackets with a second value that is no string, a claim that
generic code does not prove, and a function as a claim.

## Status

The rule explains each probe of the four folders. All but
the six above are recorded at both optimization levels.
The model agrees on all but those in the folders' `behind.json`, most of
which use a feature that it lacks
([decisions](../../../docs/decisions/semantics-compile-time.md)). A function
value with a computed default has no call in another order
(`kv_default_constant`). A constant
declared with a type has that type as a key or an element of a comprehension in
braces, where a literal is rejected (`comp_*`, #2046). On 750
random programs it differs in nothing about compile-time code.
