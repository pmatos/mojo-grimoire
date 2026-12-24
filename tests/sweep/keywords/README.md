# Feature: keyword arguments

A feature of the rule loop (#1740)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): a
call that names the parameter an argument is for, as in `f(b=1, a=2)`. It
combines with the order of an operation's operands
([operand-order](../operand-order/README.md), #1582), with when a value is
destroyed ([destruction](../destruction/README.md), #1592) and with raising
([raising](../raising/README.md), #1593).

## Rule

This rule explains the recorded result of every probe in this folder. The
first hypothesis was that a call first binds its arguments to parameters and
is then the positional call. The probes kept it, with one exception, the
order of rule 3: the arguments are evaluated as they are written, and every
later step takes them in the order of the parameters.

1. **Binding.** A parameter is *positional-only* before a `/`,
   *keyword-only* after a `*` or after `*xs`, and *regular* otherwise.
   - The positional arguments fill the positional-only and regular
     parameters from the left. `*xs` takes the rest, if there is one.
   - Each keyword fills the parameter of its name, which must not be
     positional-only, `*xs` itself, or filled already.
   - A parameter left over takes its default, wherever it stands
     (`df_skip`, `df_mid`, `mk_star_after_default`).

   A binding that fails gives one error, the first of these that applies
   (`bd_*`, `bn_*`, `er_*`, `mk_*`, `vr_*`):
   1. a parameter without a default is not filled, the first in the order of
      the declaration: "missing required argument", `arityMismatch`. So a
      misspelled name of a required parameter is reported as the missing
      parameter (`bd_unknown_missing`), and so is a positional-only
      parameter given by its name (`mk_slash_named`);
   2. a positional argument has no parameter: "unexpected argument";
   3. a keyword filled nothing, the first in the text: "unexpected keyword
      argument". A name that nothing declares, a parameter filled twice
      (`bd_twice_full`), the `self` of a method called on a value
      (`er_method_self`) and an `out` result (`ex_out_named`) all give it.

   `self` is a parameter like any other when a method is called on its
   struct: `S.m(b=1, a=2, self=s)` (`rc_method`, `rc_self_named`).

2. **The order of the errors.** One call reports the first of (`ph_*`,
   `er_*`):
   1. an error inside an argument, such as an unknown name, a nested call
      that does not fit or a raising call with no handler, in the order of
      the text;
   2. the binding error of rule 1;
   3. an argument that does not fit its parameter, by its type or because a
      `mut` parameter needs a place that can change, in the order of the
      parameters (`er_two_types_text`, `er_immut_text`);
   4. an implicit copy of a value that has none, in the order of the
      parameters (`er_notcopyable*`).

   The checks of the whole body, argument exclusivity and the use of an
   uninitialized value, also go by the parameters (`er_alias_text`,
   `er_uninit_text`, `mv_alias_*`): `f(b=x^, a=x)` is
   `argumentExclusivity`, as `f(x, x^)` is (`mv_then_read`).

3. **Evaluation.** The five steps of the operand-order rule hold. Step 1,
   which runs the nested calls and makes the temporaries, goes in the order
   of the text (`ev_calls`, `ev_tmps`, `rc_self_named`). Steps 2 to 4 go in
   the order of the parameters: implicit conversions, copies for `var`
   parameters and late getters (`cv_*`, `ev_copies`, `ev_late_call`), then
   the reads (`ev_read_after_mut`), then the transfers
   (`mv_copy_text_first`). So `f(c=r[3], a=e(1), b=r[e(2)])` runs `e(1)`,
   `e(2)`, then the getters of `b` and of `c`. A receiver is evaluated
   before every argument (`rc_receiver_order`), and a late getter passed
   `mut` is read, and stored back, in its parameter's place
   (`rc_late_mut*`).

4. **Destruction.** Nothing is added to the rule of destruction: the
   callee's `var` parameters die newest first by the declaration, then in
   the caller the temporaries, newest first by when they were made, so by
   the text for those of step 1, then the locals whose last use the call was
   (`ev_tmps`, `ev_del_mixed`). On an error edge the same holds: an
   argument written before the raising one has been made, one written after
   it has not, whatever the parameters' order (`rs_*`).

5. **Defaults.** A default is evaluated when the program is compiled, so
   its `print` never runs, and it fills its parameter in step 2, in the
   parameters' order: it is newer than every temporary of step 1 and dies
   before them (`df_materialize*`, `df_order*`). It dies on the error edge
   too (`df_raise`).

6. **Which names a call uses.** The names come from the declaration that
   the call sees:
   - of an overloaded function, a candidate that does not bind is dropped,
     and the rest are ranked as for a positional call (`ov_by_name`,
     `ov_swapped`, `ov_conv_rank`, `ov_ambig`). When none is left the error
     is the callee's "no matching" one, `noMatchingInit` or
     `noMatchingMethod`, whatever the reason (`ov_no_fit_name`,
     `ov_init_nofit`, `ov_method_nofit`). Every struct has more than one
     `__init__`, so a wrong keyword in a construction always gives
     `noMatchingInit` (`er_init_*`, `er_fieldwise_*`).
   - two overloads that differ only in the names of regular or
     positional-only parameters are one signature, `duplicate`
     (`ov_only_names`, `ov_slash_dup`); the names of keyword-only parameters
     and the `*` count (`ov_only_names_star`, `ov_star_vs_pos`), and so
     does their order, though a call then finds both (`ov_star_diff_order`);
   - a function value keeps its function's names, defaults and markers
     (`fv_swap`, `fv_star`, `fv_default`). With a written function type the
     names are the type's, and a type without names takes no keywords
     (`er_fnparam_*`, `fv_typed_positional`), nor any default
     (`fv_type_default`);
   - a call through a trait uses the names of the trait's method, and the
     arguments go to the struct's method by position (`tr_names_*`);
   - a function converts to a function type, and a method implements a
     trait's, whatever the names of the parameters, but a parameter that is
     keyword-only on either side needs the same name, at the same place, on
     the other (`tr_star_*`, `tr_trait_star*`, `fv_star_*`, `fv_type_param_star`).
     `/` does not matter (`tr_slash`, `tr_struct_slash`, `fv_slash`).

7. **Initializers.** A fieldwise initializer's parameters have the names of
   the fields (`ct_fieldwise`, `ex_fieldwise_order`). `S(copy=s)` copies
   and `S(move=s^)` moves, by the written initializer or the one that the
   traits give; `S(s)` does neither (`cp_*`).

8. **Generic functions.** Type parameters are inferred from the arguments
   in the order of the parameters: `f(b=1, a=2.5)` is `f(2.5, 1)`
   (`gi_same_T*`, `gn_*`).

9. **Operators and subscripts.** An operator passes its operand by
   position, so `s + 3` with `def __add__(self, *, rhs: Int)` lacks `rhs`
   (`rc_op_star`), and a named call takes the keyword (`rc_op_named`).
   `s[j=1, i=2]` binds to `__getitem__` as a call does
   (`rc_get_*`). `s[i=2] = v` binds the index in the same way to
   `__setitem__`, and `v` to its last parameter, keyword-only or not
   (`rc_set_*`): an index that names that parameter is an error with a
   message of its own (`rc_set_kwonly_index2`, `br_set_value_plus`). `op=`
   evaluates the index once, in the order of the text, and binds it to the
   getter first, then to the setter (`rc_set_kw_order`, `br_aug_*`). With
   several indices, by keyword or not, the getter runs as late as it does
   with one (`sb_two`, `sb_two_args`; #191), and a struct with no getter
   has no subscript to assign to (`sb_only_store`). An assignment reports,
   in this order: no getter, the getter that does not bind, the assigned
   value, the setter that does not bind (`sb_only_named_store`,
   `sb_two_few_first`, `sb_two_value`). The one index of a number or a
   `range` is named `idx` (`sb_int_name`, `sb_range_name`).

10. **Brackets.** Compile-time parameters take keywords by rule 1, in a
    call `f[m=1, n=2](…)` and in a struct's type (`br_param_*`,
    `gi_struct_param`, `gi_explicit`), but an unexpected one is reported
    before a missing one, which may still be inferred (`br_param_all_wrong`,
    `br_param_unknown`; `gn_param_missing`). Between brackets, a subscript
    included, a positional argument may follow a keyword: `s[j=2, 3]` is
    `s[3, 2]` (`br_posafter_ok`, `br_order`). An error of the arguments in
    parentheses comes before one of the parameters (`br_f_param_*`). A type
    parameter that the brackets leave out takes its type from the arguments,
    whichever it is: `f[U=Bool](1, True)` (`ta_*`).

11. **Function types.** The type of a function used as a value holds, for each
    parameter, its default value and whether it is positional-only or
    keyword-only, and a type may write them: `def(a: Int, *, b: Int = 4) thin`.
    A call of the value binds by rule 1 with those of the value's type, not of
    the function it holds (`va_default_reassigned`, `va_star_kept`,
    `va_type_default_other`). A conversion pairs the parameters in order and
    ignores the markers and the default values, but if either parameter of a
    pair is keyword-only, both must have the same name (`va_*_to_*`), also in a
    function type inside another (`va_nested*`). Inside a list the types must be
    the same, markers and default values included (`va_list_*`). A type's
    parameter with no name must be positional-only: `def(Int, b: Int)` is an
    error, `def(Int, /, b: Int)` is not (`va_unnamed_*`).

## Names of the library

The compiler names the missing parameter of a call that gives none, and
each name below was then passed by keyword. A name in that message may
still be positional-only. `lb_*` and `pr_*` hold the calls.

| Callee | Parameters |
|---|---|
| `print` | `*values`, then `sep`, `end`, `flush`; `sep` and `end` take a String or a literal and are arguments like any other (`pr_order`, `lb_print_*`) |
| `len`, `abs`, `reversed`, `Int`, `Bool`, `Error` | `value`; `len`, `Int`, `Bool` and `Error` have several forms, so any other keyword matches none (`ln_*_unknown`) |
| `range` | `end`; `start, end`; `start, end, step` |
| `divmod` | `numerator, denominator` |
| `List[T]` | `capacity`; `*, length, fill`; `*, copy`; `*, move` |
| `Array[T, n]` | `fill`; `*, copy`; `*, move` |
| `String` | `*values, sep, end`, with no `value` (`lb_string_value`); `sep` and `end` take a literal, not a String (`ln_text_*`) |
| list `count`, `index`, `try_index` | `value` |
| list `pop`; `extend`; `reserve`; `shrink` | `i`; `other`, `elements` or `value`; `capacity`; `new_length` |
| list `resize` | `length, fill`; `unsafe_uninit_length` |
| list and array `__getitem__`, `unsafe_get` | `idx` |
| array `__contains__`; `__eq__` | `value`; `other` |
| string `count`, `find`, `rfind`, `__contains__` | `substr`, then `start` for the finds |
| string `startswith`; `endswith` | `prefix, start`; `suffix` |
| string `replace`; `join`; `split` | `old, new`; `elems`; `sep, maxsplit` |
| string `strip`, `lstrip`, `rstrip` | `chars` |
| string `ascii_rjust`, `ascii_ljust`, `ascii_center` | `width, fillchar` |
| string `resize` | `length`; `unsafe_uninit_length` |
| string `__add__`, `__iadd__`, `__radd__`; `__mul__` | `other`, but `rhs` for a literal's `__add__` (`ln_literal_*`); `n` |
| string `__eq__`; `__ne__`; `__lt__` and the other orders | `rhs` for a String, `other` for a literal; `other`; `rhs`. A literal's `__eq__` and `__ne__` take `rhs` alone |
| operators of `Int` and `Bool` | `rhs`; `value` for the reflected ones, but `rhs` for `__rfloordiv__` and `lhs` for those of `Bool`; `exp` for `__pow__`, `base` for `__rpow__` (`lk_nm_*`) |
| `enumerate`; `map`, `filter`; `iter`, `next` | `iterable, start`; `iterable, function`; `iterable`, `iterator` (`lk_it_*`) |
| every type `T` | `T(copy=x)`, `T(move=x)` (`lk_cs_*`, `lk_cp_*`) |

The arguments run in the order of the text, as in any call (`lk_rs_*`).

`T(copy=x)` acts as `x` given by value: it moves `x` at its last use and copies
it otherwise. `T(move=x)` of a variable needs a copy that may be implicit. A
value that no variable holds is not copied by either, but moves once more when
a variable takes it.

These take no keyword, though the message names their parameters
(`lb_only_*`, `lb_min_named`, `lb_list_append_bad`): a list's `append`,
`insert`, `__contains__`, `__eq__`, `__ne__` and `__iadd__`, a String's
`removeprefix` and `removesuffix`, and `min` and `max`.

## Syntax errors

These come from the text alone, before any argument of the call is checked,
and after the errors of earlier statements. The model has no class for a
syntax error, so they are listed here and not recorded; the parser's tests
take them in step 4.

| Program | The compiler's error |
|---|---|
| `f(a=1, 2)` | positional argument must not follow a keyword argument |
| `f(a=1, a=2)`, also with an unknown `f` or an unknown name in an argument | keyword argument 'a' was already used, at the second |
| `s[i=2, i=3]`, `f[T=Int, T=Int](1)` | keyword parameter 'i' was already used |
| `f((a)=1)`, `f(p.x=1)`, `f(1=1)`, `f(True=1)` | expected ')' in call argument list |
| `f(if=1)`, `f(var=1)`, `f(ref=1)`, `f(a=)`, `f(*, a=1)` | unexpected token in expression |
| `def f(a: Int, *)` | '*' marker is not allowed at end of argument list |
| `def f(/, a: Int)` | '/' marker cannot be used at the start of the argument list |
| `def f(a: Int, *, b: Int, /)` | cannot specify '/' marker after '*' marker |
| two `*`, a `*xs` and a `*`, or two `/` | cannot have two '*' (or '/') markers |
| `def f(a: Int = 1, b: Int)` | required positional argument follows optional positional argument |

The name before `=` is an identifier, `mut` or one in backticks included
(`nm_*`). A word in backticks is a name anywhere, also a keyword, `True`, `_` or
one that starts with a digit, and `` `a` `` is `a` (`nm_quoted_*`). Backticks do
not change a word that has a meaning only by its place, such as `mut` or
`raises` (`nm_quoted_conv`, `nm_quoted_raises`). Newlines may stand on either
side of the `=` (`ex_newlines`), and `f(a == 1)` is a comparison
(`nm_shorthand`, `ex_cmp`).

## Classes

"Unexpected keyword argument", "unexpected keyword parameter" and the
message of rule 9 on the new value have a class of their own,
`unexpectedKeyword`, as the human ruled on 2026-12-21. #352 kept
`arityMismatch` for a wrong number of arguments.

## The model

The model agrees with 1,187 of the 1,223 probes. This folder's own `behind.json`
lists the others under #1740. It reports them as outside the subset, or as
a syntax error, by cause:

- members and functions of the standard library that it lacks (`lb_*`), a
  `flush` that is no literal, and arguments of the library with effects out
  of the order of its parameters (`ln_resize_swap`);
- `T(copy=x)` at the last use of `x`, which it copies (`lk_cs_last*`), and the
  copy of a value given to a method (`lk_cs_value_*`);
- `s[i, j] op= v`, or a member of `s[i, j]`, with keywords that have effects
  out of the order of the parameters (`rc_set_kw_order`);
- a setter called by its name, with its value before its index, when the
  getter gives another type than the setter takes (`mx_lib_s1`);
- a type argument written in a call of a method (`ta_method*`), in a use of a
  function as a value (`ta_value*`);
- a call of a function value whose keywords have effects out of the order of
  the parameters (`va_order*`);
- a parameter `*xs` (`vr_*`), a name in backticks with a space
  (`nm_quoted_space`), and a default value other than a literal (`df_*`);
- constructs of other features: `assert` and a result `ref[a, b]`.

Some differ for a reason that needs no keyword: `va_literal_merge` (a literal of functions whose types
differ is ambiguous), `ta_variable` and `ta_function` (a variable or a function
where a type argument stands).
`ln_end_none` differs too: `end=None` is `notPrintable` in the model.
Of the `nm_*` probes, only `nm_quoted_space` is left.

## Left out

- `**kw`, which gathers the unknown keywords in a dictionary: the model has
  no dictionary. On the compiler it takes every keyword that rule 1 leaves
  over, a second value for a filled parameter included, which may be a
  compiler bug: its record is
  [issue-1740.json](../../../docs/conformance/compiler-bugs/issue-1740.json).
- `print(…, flush=True)` prints what it prints without it (`pr_flush`).

## Probes

- `bn_SIG_N` (`binding.cases.json`): generated calls of eight signatures.
- `o2_XY` (`pairs_*.cases.json`): `f(b=Y, a=X)`, and `o3_XYZ_PERM`
  (`triples_*.cases.json`): three operands written in the order `PERM`. The
  kinds: `E` a call, `G` a late getter, `H` one with a call in its index,
  `V` a variable that `M`, a call, changes, `N` a temporary borrowed, `L` a
  local borrowed for the last time, `W` a temporary, `C` a copy and `X` a
  transfer into a `var` parameter.
- `ph_XY` (`phases.cases.json`): `f(b=Y, a=X)` with an error in each: `U`
  an unknown name, `K` a raising call, `Q` a nested call that does not fit,
  `B` a wrong type, `M` a literal passed `mut`, `D` a copy that is not
  allowed, `G` no error.
- By family: `bd_` binding, `mk_` markers, `df_` defaults, `vr_` `*xs`,
  `er_` errors, `ev_`, `mv_`, `cv_` and `bo_` evaluation, `mu_` exclusivity,
  `rs_` raising, `ov_` overloads, `fv_` and `va_` function values, `tr_` traits, `gi_`
  `gn_` and `ta_` generic functions, `ct_` and `cp_` initializers, `rc_`
  receivers, operators and subscripts, `br_` brackets, `lb_` and `pr_` the
  library, `nm_` names and `ex_` other constructs.
- `mx_`: keywords with conditionals and `@implicit` (`mixed.cases.json`,
  `conversions.cases.json`), also in calls of the library and in subscripts
  (`mx_lib_`, `mixed_library.cases.json`; `lk_`, `library2_1.cases.json` to `library2_4.cases.json`), with views (`mx_view_`, and
  `vk_` for the names of their methods, `views.cases.json`) and with function
  values and type arguments (`mx_ty_`, `mixed_types.cases.json`), and
  initializers that only a keyword tells
  apart (`initializers.cases.json`).

The rule was also checked, without recording, on 6,600 generated calls of
random signatures (rules 1 and 2), 900 orders of three operands (rules 3
and 4) and 150 calls of three arguments with an error in each (rule 2) and none
disagreed. The programs that predict and compare are in the project files
under `keywords/`.
