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
     `v_t_u8`, `u_list_mixed`, `v_t_int_lit_big`): a literal
     that does not fit is `violatedConstraint` for a number (`l_int_float`)
     and `noMatchingInit` for the rest (`l_str_int`, `l_none`). A nested list literal is
     an `Array`, so its length counts (`v_t_nested`, `u_list_nested`).
     Dictionaries, sets, arrays and tuples do the same (`v_t_dict`,
     `v_t_array`, `v_t_tuple1`).
   - `Optional` takes any value (`v_t_opt_i`, `v_t_opt_s`), an `Optional` as
     it is (`v_t_opt_opt`), and `None` gives `Optional[None]`
     (`v_t_opt_none`).
   - A comprehension gives a `List` its type, and is `missingMethod` for an
     `Array` (`l_comp_arr`). A `Span` takes a list or an array, and no literal
     (`l_span_*`).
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

### Decorators

A decorator changes nothing in what a program does: copies, deaths, references
and results are the same (`i_plain`, `i_owner`, `i_ref`, `i_raises`,
`i_method`, `z_*`). It only adds rejections.

1. **Inline levels.** `@always_inline` (also `()`), `@always_inline("nodebug")`,
   `@no_inline` and `@inline(.always | .nodebug | .never | .automatic)` each give
   one. Two levels on a function are an error unless they are the same
   (`z_both`, `dc_c_level_never_no`, `dc_c_auto_always`). They stand on any
   function, `main` and a nested one too, in any order with the others
   (`i_main`, `i_nested`, `z_order_static`).
   - `@inline(e)` takes any `e` that has a value of the type `InlineLevel` at
     compile time: a constant, also one declared later, a member of a struct,
     a parameter in brackets, a conditional or a call (`inl_const`,
     `inl_later`, `inl_param`, `inl_ifconst`, `inl_call`). `InlineLevel` needs
     no import, and has `==` and `!=` but no text (`inl_print*`, `inl_ne`).
   - The value counts, not how it is written: it conflicts with another level
     (`inl_two*`), and rule 5 sees it for each value of the parameters
     (`inl_param_rec*`).
   - `@inline(3)` and `@inline(True)` are `typeMismatch`. A string, no argument
     and two arguments are `invalidDecorator` (`inl_str`, `inl_none`,
     `inl_twoargs`). An unknown name in `e` is an error of the function,
     called or not, after its own signature and after the bodies of earlier
     functions (`inl_unused_bad`, `inl_bad_order*`).
2. **Where the others stand.** On functions and methods `@deprecated`,
   `@doc_hidden` and `@export`; on structs `@deprecated`, `@doc_hidden`,
   `@align(n)` with a power of two, and `@fieldwise_init`, in any order
   (`dc_s_align_fieldwise`); on traits only `@deprecated`
   (`dc_s_hidden_trait`); on a constant `@doc_hidden` and `@deprecated("…")`;
   on a field only `@doc_hidden`. `@deprecated` needs a
   reason or `use=f` with a declared `f` (`dc_s_deprecated_*`, `dc_h_dep_*`).
3. **Unknown ones.** A name that means nothing is `unknownVariable`
   (`i_unknown`), and one that is something else is `invalidDecorator`
   (`i_unknown_int`), as most other errors of decorators are.
4. **Which error is first.** The errors of known decorators come before unknown
   ones, and of each kind the last written is first (`dc_c_order_*`). A known
   one belongs to the signature: after its types, before the receiver and a
   redefinition, and found by an earlier body that calls the function
   (`dc_o_call_before`, `dc_o_method_own_self`, `dc_q_free_dup_known`). An
   unknown one on a function or a method comes right after its body, before the next
   declaration (`dc_q_call_before_unknown`, `dc_q_main_unknown`, and `late_*` in
   [decorator-arguments](../decorator-arguments/README.md)). Those of a struct come at
   the end of its own declaration (`dc_o_struct_field`, `dc_o_struct_method`),
   with the known ones of its initializers and destructor before them
   (`dc_o_init`, `dc_o_deinit`). A name in the origin of the result comes before the
   decorators of the function (`dc_q_fun_conv_known`, `order1_*`, `order2_*`), and the decorators of the second
   of two methods of one name before the `duplicate` (`dc_o_method_dup`).
5. **Recursion.** An always inlined function that reaches itself through such
   functions alone is an error (`i_rec`, `i_rec_mutual`), also a generic one, an
   initializer, an operator, a destructor and a default of a trait
   (`dc_r_*`), but not through another function (`i_rec_half`), nor when neither
   `main` nor an exported function reaches it (`i_inf_unused`). Calls in dead
   code do not count (`dc_r_dead_if`, `dc_r_and_const`). It comes after every
   other error (`z_inl_rec_vs_type`, `dc_r_vs_inst`).
6. **`@export`** makes a function compiled though nothing calls it, so its errors
   of instantiation count (`dc_x_unused_inst`). Its symbol is the string given or
   its name, and no two are the same (`dc_s_export_same`, `dc_x_two_structs`,
   `dc_x_name_main`).

7. **On a function inside another**, plain or a closure, decorators are those of a
   function (`nest_*`), with the same errors. Four things depend on where it stands:
   - `@deprecated(use=g)` may name anything in scope there (`nest_n_use_file`), but not
     the function itself (`nest_n_use_self`).
   - A decorator that is the name of a variable is `valueAsType` (`nest_c_local`), the
     name of the function itself `notCaptured` (`nest_c_self`), any other declared name
     `invalidDecorator` (`nest_n_g`), and else it is `unknownVariable` (`nest_unknown`).
     This error comes after those of the body (`nest_c_unk_body`).
   - `@export` on one with parameters in brackets is `invalidDecorator` (`nest_exportgen`).
   - Before `pass` or `...` a decorator is accepted and means nothing, even an
     unknown one (`nest_pass_*`).

`@always_inline("builtin")` also limits the body to operations that the compiler
evaluates itself (`i_builtin`, `dc_b_*`), whose rule is in
[builtin-inline](../builtin-inline/README.md). `@unavailable`, `@stable`, a computed
`@align` and unknown decorators with arguments are in
[decorator-arguments](../decorator-arguments/README.md). `@explicit_destroy` is a
feature of its own (`dc_t_*`, #2051).

`@staticmethod` makes a method without a receiver (#781). `S.f(x)` calls it, and
so do `Self.f(x)` and `s.f(x)`, which runs what finding `s` runs and then
`S.f(x)` (`st_basic`, `st_self`, `st_inst_temp`); the rule, and what a call chooses
when an ordinary method has the same name, is in
[static-methods](../static-methods/README.md). A parameter called `self` is then an
ordinary one (`st_static_selfT`). An ordinary method can be called through the
struct with its receiver as an argument (`st_plain_call_type`).

### Docstrings, `...`, `assert`

- A string literal alone as the first item of a module, function or struct, or
  anywhere in a block, does nothing (`doc_*`). At the top level only the first
  item can be one, and it must be a single plain or raw literal
  (`doc_mod_two`, `doc_after_import`, `doc_paren`, `doc_t`). An unknown
  escape in it is an error (`doc_escape`). `__doc__` does not exist
  (`doc_name`).
- `...` as a statement or as the member of a struct does nothing (`el_*`).
- In a raw string, `r"…"` or `R"…"`, a backslash and the character after it
  both stay, a quote included, which then does not end it (`rs_*`).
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
4. A conditional with an assignment in an arm is a reference to one of two
   places when both arms are places of one type in memory once it is done
   (`wc_arm_ref`, `wc_arm_ref_two`), and else a new value (`wc_arm_value`).
5. It happens in the turn of its operand, so `a + (a := e(3))` reads the new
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

`u_*` and `v_*` are types without parameters on variables, where `v_t_*` convert
to `W` so that the error names the type found, and `p_*` on parameters. `i_*`,
`z_*` and `dc_*` are decorators, `nest_*` those of nested functions, `st_*` static
methods, `doc_*` docstrings, `rs_*` raw strings, `el_*` `...`, `a_*` `assert`,
`wa_*`, `wb_*` and `wc_*` `:=`, `ra_*` typed `ref` bindings, and `mx_*` several of
these forms in one program, with chains, comprehensions and `with`. Eight programs
whose docstring is a syntax error (`doc_*`) are in
`tests/parse/small_forms.cases.json`, and eleven whose decorator is one in
`tests/parse/decorators.cases.json`.

## Rejections with no class

| Diagnostic | Probe |
| --- | --- |
| expressions must not appear at file scope | `doc_mod_two` |
| invalid escape sequence | `doc_escape` |

Two programs on `@inline(e)` have such an error too and are not recorded: a level
that is a run-time variable, and one whose condition is. Nor are decorators of a nested
function that stand before a statement other than a `def`, on the line of their `def` or
with nothing after them.

## Status

`behind.json` lists the probes on which the model is behind. One of them is a
bug of its own: `List[T](e)` with observable copies (`v_t_ctor_typed_copies`,
#1829). The model follows the rules above (step 4), and agreed with the
compiler on 357 of 360 random programs with `:=`; the other three differ only in
`take(x, xs[1])`, which moves `x` once more (#1594). What it leaves out:

- `(a, b) := …` (`wb_unpack`);
- `print(n += 1)`, an error that the compiler has no class for and the model
  reports as one of syntax (`wb_op_assign`);
- `pop` on a list whose type a parameter leaves open, a constraint that nothing
  proves (`p_mut_clear`).

On decorators it is behind on purpose:

- `@explicit_destroy`, which is outside it;
- `@always_inline("builtin")` on a closure, whose call is no such operation in the
  model (`nest_c_builtin`), and the class of `nest_n_use_self`;
- a decorator where the text allows none, before a field, `var` or `if`, dotted,
  or on the line of its `def`, which it reports as a syntax error;
- two orders of errors in rule 4: a struct that a body before it constructs
  (`dc_o_make_before*`), and an unknown origin in the type of a view (`order1_b9`, `order1_c1`).
