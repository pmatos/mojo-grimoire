# Feature: small forms

A feature of the rule loop (#1819)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): short
forms that public Mojo programs use often. Chained comparisons are in
[chains](../chains/README.md) and `else` on loops in
[loop-else](../loop-else/README.md). Which text parses is the rule of
[syntax](../syntax/README.md) (#1600); this one says what the forms mean and
how they are typed.

## Rule

This rule explains the recorded result of every probe in this folder.

### A type without its parameters

`List`, `Dict`, `Set`, `Optional`, `Array`, `Tuple`, `SIMD`, `Scalar` and
`Span` can stand without their parameters, or with some of them as `_` or
`...` (`u_list_underscore`, `u_dict_val`).

1. **A variable or `ref` with an initializer** takes the missing parameters
   from it, and is then of that type for good: `var xs: List = [1, 2]` is
   `var xs: List[Int] = [1, 2]`, with the same copies, moves and order
   (`u_list_lit`, `v_t_typed_copies`, `v_t_order`).
   - A value of the type gives its own (`u_list_call`, `u_list_var_move`,
     `u_ref`), and is copied or moved as for any variable
     (`u_list_var_copy`, `implicitCopy`).
   - A literal gives the type its first element has alone: `Int` for `1`,
     `Float64` for `1.5`, `String` for `"a"` (`v_t_int`, `v_t_str`). The
     others convert to it: `[1.5, 2]` and `[UInt8(1), 2]` are fine, while
     `[1, 2.5]` and `[300, UInt8(3)]` are rejected (`v_t_float_int`,
     `v_t_u8`, `u_list_mixed`, `v_t_int_lit_big`). A nested list literal is
     an `Array`, so its length counts (`v_t_nested`, `u_list_nested`).
     Dictionaries, sets, arrays and tuples do the same (`v_t_dict`,
     `v_t_array`, `v_t_tuple1`).
   - `Optional` takes any value (`v_t_opt_i`, `v_t_opt_s`), an `Optional` as
     it is (`v_t_opt_opt`), and `None` gives `Optional[None]`
     (`v_t_opt_none`).
   - An empty literal, or `List()`, says nothing: `noMatchingInit`
     (`u_list_empty`, `u_dict_empty`, `u_list_ctor_noparam`). A value of
     another type is `typeMismatch` (`u_list_wrong`, `u_list_array`).
2. **A parameter** without them makes the function generic: `def f(xs: List)`
   takes a list of any element (`u_param`, `p_two`, `p_dict`). Its body knows
   nothing of the elements, which is checked once, used or not: it cannot copy
   or print them (`p_elem`, `p_elem_print`, `p_unused_bad_body`), nor drop a
   list that it owns (`p_var`). An overload with the parameters
   written wins (`p_overload`).
3. **Anywhere else** it is `invalidType`: a variable with no initializer, a
   field and a result (`u_list_noinit`, `u_field`, `u_ret`). Inside
   another type it is `typeMismatch` (`u_list_nested_ty`, `v_t_nested_ann`).
   `List[]`, or some parameters given and the others left out with no `_`, is
   `arityMismatch` (`u_list_brackets`, `u_dict_one`).

### Decorators on functions

`@always_inline`, `@always_inline("nodebug")`, `@no_inline`,
`@inline(.always)`, `@export`, `@deprecated("…")` and `@doc_hidden` change
nothing in what a program does: copies, deaths, references and errors are the
same (`i_plain`, `i_owner`, `i_ref`, `i_raises`, `i_method`, `z_*`). They
stand on any function, a method, a nested one and `main` too, in any order with
`@staticmethod` (`z_order_static`, `i_nested`, `i_main`). They only add
rejections:

- a call of an `@always_inline` function that reaches itself through such
  functions alone (`i_rec`, `i_rec_mutual`, `z_inl_rec_method`), but not
  through another function (`i_rec_half`), nor when it is never called
  (`i_inf_unused`). It comes after every error of types and of
  initialization (`z_inl_rec_vs_type`, `z_inl_rec_vs_uninit`);
- both inline levels on one function, a wrong argument, or a struct
  (`z_both`, `i_other`, `i_struct`).

`@always_inline("builtin")` also limits the body to operations that the
compiler evaluates itself (`i_builtin`, `i_builtin_print`); which ones is left
out.

`@staticmethod` makes a method without a receiver (#781). `S.f(x)` calls it,
and so do `Self.f(x)` and `s.f(x)`, which evaluates `s`, drops it unless it is
used later, and then evaluates the arguments (`st_basic`, `st_self`,
`st_inst_temp`). A parameter called `self` is then an ordinary one
(`st_static_selfT`). It wins over a method of the same name that would also
fit (not recorded, see [Status](#status)). An ordinary method can be called through the
struct with its receiver as an argument (`st_plain_call_type`).

### Docstrings, `...`, `assert`

- A string literal alone as the first item of a module, function or struct, or
  anywhere in a block, does nothing (`doc_*`). At the top level only the first
  item can be one, and it must be a single plain or raw literal
  (`doc_mod_two`, `doc_after_import`, `doc_paren`, `doc_t`). An unknown
  escape in it is an error (`doc_escape`). `__doc__` does not exist
  (`doc_name`).
- `...` as the body of a function does nothing (`el_fun`).
- `assert c, m` evaluates `c` and then `m`, also when `c` is true
  (`a_msg_call`), as two borrowed operands of one call (`a_owner`,
  `a_changes_msg`). With the default options it then does nothing, even when
  `c` is false (`a_false`, `a_const_false`). `c` must be a `Bool`, and nothing
  is converted to it (`noMatchingInit`, `a_int`, `a_struct`); `m` is any value
  that can be written (`a_msg_int`). `assert False` does not end a path
  (`missingReturn`, `a_ret`).

### `x := e`

1. It assigns `e` to `x` as the statement `x = e` does, conversion, copy or
   move included (`wa_conv`, `wa_T_place`, `wb_T_move`), and its value is `x`.
   The target is any place that a statement can assign, or a setter
   (`wa_elem`, `wa_field`, `wa_getter`).
2. `x` must exist: `:=` declares nothing (`unknownVariable`,
   `wa_setter_only_new`). It must be able to change (`immutablePlace`,
   `wa_readonly`, `wa_loop_i`), and may be uninitialized (`wa_uninit`).
3. The value of the expression is a borrowed `x` when its type lives in memory:
   a `T` is not copied when it is borrowed (`wa_T_later`), a later operand's
   change to it is seen (`wb_T_then_change`), and an owner copies it, or moves
   it at its last use (`wa_T_take_later`, `wa_T_take`; `implicitCopy`,
   `wa_M_take`). For a register-passable type, such as `Int`, it is the value
   that was assigned (`wb_I_then_change`), which cannot be passed `mut` or
   bound by `ref` (`wa_mut`, `wa_ref_bind`).
4. It happens in the turn of its operand, so `a + (a := e(3))` reads the new
   `a` (`wa_value_rev`), and where a condition skips it, nothing is assigned
   (`wa_and`, `wb_uninit_branch`).

`ref x: T = y` needs `T` to be the type of `y`, with no conversion
(`ra_*`).

## Where the compiler is likely wrong

`var xs: List = [1] if c else [2, 3]`, a conditional expression as the
initializer of a type without its parameters, crashes the compiler unless both
arms are calls that give the full type. No probe can record it; it has a draft
report (#177).

## Probes

`u_*` and `v_*` are types without parameters on variables, where `v_t_*`
convert to `W` so that the error names the type found, and `p_*` on
parameters. `i_*` and `z_*` are decorators, `st_*` static methods, `doc_*`
docstrings, `a_*` `assert`, `wa_*` and `wb_*` `:=`, and `ra_*` typed `ref`
bindings.

## Rejections with no class

| Diagnostic | Probe |
| --- | --- |
| function has recursive call to 'always_inline' function | `i_rec` |
| function has conflicting inline level from a previous '@no_inline' decorator | `z_both` |
| '@always_inline' operand must be "nodebug" or "builtin" | `i_other` |
| '@always_inline' decorator takes 0 or 1 arguments, found 2 | `i_twoargs` |
| '@no_inline' cannot have arguments | `i_no_inline_call` |
| '@staticmethod' cannot have arguments | `st_args` |
| only methods on structs may be declared static | `st_free` |
| unsupported compiler decorator | `i_unknown_int` |
| expressions must not appear at file scope | `doc_mod_two` |
| 'xs' abandoned without being explicitly destroyed | `p_var` |
| lacking evidence to prove correctness | `u_param_mut` |
| invalid escape sequence | `doc_escape` |
| '@always_inline("builtin")' does not support MLIR operation … | `i_builtin_print` |

## Status

`behind.json` lists the probes on which the model is behind. One of them is a
bug of its own: `List[T](e)` with observable copies (`v_t_ctor_typed_copies`,
#1829). Next is step 4, the model.

Two programs that the compiler accepts are not recorded, because the model
reads them but keeps static methods by name, so its printer gives back another
program and the build fails. Step 4 changes that and records them:

- a struct with a static `f() -> Int` that returns 1 and a method
  `f(self) -> Int` that returns 2: `print(S1.f(), S1().f())` prints `1 1`;
- a struct whose `__init__(out self)` is marked `@staticmethod`, which changes
  nothing.
