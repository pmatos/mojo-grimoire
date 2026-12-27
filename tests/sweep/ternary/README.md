# Feature: conditional expressions

A feature of the rule loop (#1753)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): the
conditional expression `a if c else b`, with its *condition* `c` and its two
*arms*, `a` and `b`. It combines with settled rules: the order of operands
([operand-order](../operand-order/README.md), #1582), copies and moves
([transfers](../transfers/README.md), #1594), deaths
([destruction](../destruction/README.md), #1592), raising
([raising](../raising/README.md), #1593) and the type of a literal
([literal-types](../literal-types/README.md), #1598).

## Rule

This rule explains the recorded result of every probe in this folder and in
[ternary-types](../ternary-types/README.md), which holds most of the probes
of rule 2 (`tw_*`, `tr_*` and `te_E_A_B`, below). The first hypothesis was that a conditional is a reference when both arms are
places of one type, and a value otherwise. The probes kept it, but "place"
is narrower here than elsewhere: an element of a list and a `ref` binding
do not count (rule 3).

1. **Evaluation.** The condition is evaluated, then only the arm that it
   chooses (`ev_chain`, `ev_nest_mid`, `cd_booltmp`). A condition is tested
   for truth as that of an `if` is: a number, a `String`, a list, an
   `Optional` or a struct with `__bool__` will do, while `None`, a list
   literal and a struct without one are `missingMethod` (`cd_*`). A
   conditional is a nested call in the operand-order rule: its condition
   and its arm run in step 1, in the order of the text, with a late getter
   in an arm (`oo_cond_calls`, `oo_cond_changes`, `oo_getter_arm`).

2. **Type.** The two arms get one type, found in this order (`tw_*`,
   `te_*`, `tn_*`, `tr_*`). A list literal in an arm takes the type
   expected of the conditional, if there is one. Then:
   - arms of one type have that type. Literals are of one type when their
     values are equal, and then take their default type: `1 if c else 1` is
     an `Int` (`tn_same_lit`, `lt_F_same`, `lt_F_eqval`);
   - if exactly one arm converts to the type of the other by itself, that
     type: `1 if c else x` has the type of `x`, and `n if c else o`, with an
     `Int` and an `Optional[Int]`, is an `Optional[Int]` (`tw_i_v8`,
     `tw_vi_vo`, `tw_C_D`);
   - otherwise, if a type is expected and both arms convert to it, that
     type: `var x: Float64 = 1 if c else 2.5`,
     `var o: Optional[Int] = 1 if c else None` (`te_F_i_f`, `te_Oi_i_N`,
     `te_C_vi_D`). So do two literals of different values, as in
     `var x: Float64 = 1 if c else 2` (`lt_*`);
   - otherwise two literals of one kind have their default type:
     `1 if c else 2` is an `Int` (`lt_int`, `lt_arg`, `lt_Of`);
   - a list literal must become a value of the type expected, or else of the other arm's type. Where that
     is no list, array or number it is `noMatchingInit`, whichever arm runs (`la_*`);
   - otherwise it is `typeMismatch`: an "ambiguous merge" when each arm
     converts to the type of the other, as `1` and `2.5` do (`tw_i_f`,
     `tn_mutual`), "not compatible" when neither does (`tw_vi_vf`), even
     when both would convert to a third type (`tn_common`).

   The result then converts to the expected type as any value of its type
   would. So `var x: Float64 = 1 if c else 1` is `typeMismatch`: the arms
   make an `Int`, which does not convert (`te_F_i_i`). The same holds of
   `(1 if c else 2) if c else 3`, whose first arm expects nothing and is an
   `Int` (`lt_nest`, `lt_nest_l`).

   A type is expected by a `var` with a type, an assignment, a `return`,
   and an element of a list or tuple literal that has one itself, through
   parentheses too (`tc_ret`, `tc_assign*`, `tc_field_set`, `tc_tuple`,
   `tn_paren`). A store through a subscript, `s[i] = 1 if c else 2`, expects
   what the getter gives, for a struct's own setter, a lane of a vector and
   a `Dict` alike (`st_*`). Nothing is expected by an argument of a call, a method or
   an initializer, an operand, the right of `+=`, or an arm of another
   conditional: `g(1 if c else None)` is `typeMismatch` whatever `g` takes,
   and so is `var x: Float64 = 1 if c else 2 if c else 2.5` (`tc_ctxarg*`,
   `tc_method_arg`, `st_own_call`, `tc_field`, `tc_elem`, `tc_aug`, `op_iadd`, `tn_op_mixed`, `tc_neg`,
   `tn_nest3e`, `tn_nest_opt`, `tc_nest_*`).

3. **Place or value.** An arm *names storage* when it is a variable, a
   parameter of any convention, `self`, or a field of one of these at any
   depth, with parentheses or without. A `ref` binding, the variable of a
   `for` loop, an element of a list, a tuple or a struct, a field of one of
   these, a call that returns a reference and another conditional do not
   name storage (`pu_*`, `pc_*`, `pd_elem_*`, `pd_ref_field`,
   `pd_loopvar`, `pd_rgetter`). Nor does a `read` parameter of type `Int`,
   `Bool` or any `TrivialRegisterPassable` struct, which has no reference
   to give anywhere (`ps_ro_int_ref`, `pd_ref_int_ro`,
   `ps_mix_int_mut_ro`, `pd_trp_read`), though a field of a `read`
   parameter does (`pd_int_read_field`).

   The conditional is a **place** when both arms name storage and have one
   type, with no conversion, and at most one of them is a transfer `x^`.
   Otherwise it is a **value**.

4. **A place** is a reference to the storage that the condition chose.
   - It is read, borrowed, bound by `ref` or copied from as any reference
     is, and nothing is copied until its user copies (`pu_xx`, `pl_*`,
     `pd_list_elem`). It is read in step 3 of the operand-order rule, so it
     sees what a later operand changed (`oo_place_then_ch`, `oo_binop`).
   - It can be changed when both arms can: passed `mut`, assigned, with
     `+=`, through a field or a `mut self` method (`pl_mut_*`,
     `sy_assign_to`, `sy_aug_to`, `pl_field_set`, `pl_method_t`).
     Otherwise that is `immutablePlace` (`pr_ro*`, `pc_xo`).
   - It refers to **both** arms, whichever was chosen. Both stay alive
     until its last use (`pl_use`, `te_refbind_death2`); both must be
     initialized, even to be assigned, and even when the condition is
     `True` (`pd_uninit_*`, `dc_place_uninit`); a change of either
     invalidates a reference into it (`iv_ref_elem`, `iv_mut_through`);
     another argument that is either of them breaks exclusivity
     (`ax_mt_*`); and a function returns it as a reference only with both
     in its origin (`pr_ret*`).
   - One arm written `x^` moves nothing. The place is read-only, and an
     owner copies from it (`px_Xx`, `pt_Xx`, `pt_xX`, `pm_Xx`). This is a
     likely compiler bug, with a draft report in
     [issue-1753.json](../../../docs/conformance/compiler-bugs/issue-1753.json).
   - An owner always copies from it, a last use included: `var z = x if c
     else y` copies (`pl_var`, `pl_take`), and a type that cannot be copied
     is `implicitCopy` (`mm_pl_take`, `pf_list_var`, `co_xx`).
   - Assigned a value, as in `(x if c else y) = e`, the value is evaluated
     first, but a call that writes its result in place runs after the
     condition and after the old value of the chosen arm has died
     (`as_target_order`, `so_flag_*`, `as_target`). `+=` evaluates the
     condition first (`as_target_aug_order`).

5. **A value** is a new value, made as if the chosen arm initialized it.
   - An arm that is a place is given to an owner, by the rule of
     transfers: a variable at its last use moves, as does a field that the
     program assigns before it reads it again (`so_field_last`), and any
     other place is copied, then and there
     (`mx_use_place_val`, `mx_use_place_val_later`, `pu_ee`, `pu_rr`,
     `pu_nn`). So `use(l[0] if c else l[1])` copies the element, though
     `use` only borrows, and a type that cannot be copied is
     `implicitCopy`, also when it would be the last use (`mm_pl_mix_use`,
     `pd_nocopy_*`, `co_xv`). A transfer `x^` moves (`px_XX`, `pt_Xe`).
   - An arm that is a value, such as a call or a value conditional, is
     made and then moved once into the result: a type with its own move
     initializer runs it once for each conditional around the call
     (`mv_vv_use`, `mn_chain_v`). A copy goes straight into the result
     (`mn_xv_take_u`, `mn_refcall`).
   - An arm converts to the type of rule 2 in the arm, so only when it is
     chosen; the conversion of the result to what its user takes comes
     after, as for any operand (`cv_arm`, `cv_ctx*`, `cv_after*`).
   - What other operands change afterwards does not reach it
     (`oo_val_then_ch`, `oo_elem_then_ch`, `iv_cond_grow`).
   - The result is then a call's result in every way: a temporary that
     cannot be passed `mut` or assigned (`immutablePlace`, `vv_mut`,
     `mx_mut`, `er_assign_val`), that a `ref` binds unless its type is
     register-passable (`vv_ref`, `pd_ref_elem`; `pd_ref_int_val`,
     `escapingReference`), and that is made in the variable, field or
     element that it goes to. The old value of an element dies between the
     making of an arm's value and its move (`mn_store_elem`,
     `so_elem_copy`).
   - An element whose index is a call is found first, once, then the condition runs, and the
     arm's value goes into the element as it does with a constant index (`ix_*`).
   - Assigned to a variable that an arm itself names, the chosen arm's
     value is made elsewhere when it comes from that variable, and then
     moved in: `x = x if c else mk()` moves twice when `c` holds
     (`so_self_val`, `so_set_*`). The same goes for a place that may be the
     target, as in `x = x if c else y` (`as_self_*`).

6. **Deaths.** Nothing is added to the rule of destruction. Where the arms
   split, a value that only the other arm uses dies right after the
   condition, before the chosen arm runs (`te_field_val`, `ra_arm_drop`),
   and a temporary of the condition or of an arm dies where it was last
   used (`te_tmp_*`). A place uses both arms, so nothing dies at its split
   (`te_field_mixed` against `te_three_place`). A copy that only fills a
   variable that nothing uses is not made (`so_unused_*`), while `_ =` is a
   use (`so_discard_mix`).

7. **Raising.** A raising condition or arm needs a handler, whichever arm
   runs (`ra_nohandler*`), and its error leaves from there by the rule of
   raising: a value that an arm moved into the result dies on the error
   edge of a later operand (`ra_xfer`).

8. **A condition known when the program is compiled.** A number made there from a text, `Int("1")`
   or `Float64(s)`, is `ambiguousCall` in the arm that never runs, at any depth, though it is fine
   in one that may run (`kn_*`). `True` or `False` as the condition skips the
   other arm for the checks of the whole body: an arm that is never chosen
   may read an uninitialized variable, and moves nothing (`dc_uninit_*`,
   `dc_move`). The types of both arms still have to merge (`dc_merge`,
   `tn_ctlit`), and a place still uses both arms (`dc_place_uninit`,
   `so_const_place_live`).

9. **The order of the errors.** One conditional reports the first of
   (`er_*`):
   1. an error inside the condition, then its truth;
   2. an error inside the first arm, then inside the second, a raising
      call with no handler included;
   3. arms that do not merge;
   4. an implicit copy in an arm of a value (`er_copy_vs_expected`);
   5. a result that does not convert to what is expected;
   6. the implicit copy of a place, which its owner makes
      (`er_place_copy_vs_expected`).

   The first four come before any error of a later operand
   (`er_merge_vs_later*`, `er_misfit_vs_merge`, `er_copy_vs_later`), and
   the last two after an error inside one (`er_fit_vs_later`,
   `er_place_copy_vs_later`). The checks of the whole
   body, such as an uninitialized value, come last (`er_uninit_vs_merge`).

10. **`or` and `and` on values.** `a or b` on a type other than `Bool` gives
   one of its operands, as a value: it is `a if a else b` with `a` made once,
   and `a and b` is `b if a else a` (`oo_1` to `oo_16`, `op_*`, `oq_*`).
   - It is never a place, even when both operands are variables of one type:
     the chosen one is copied, or moved when this is its last use (`oo_2`,
     `oo_3`, `op_8`, `oq_1`). An argument that only borrows copies it too
     (`op_10`). An element, and what a call's reference refers to, are always
     copied (`op_5`, `op_6`, `oq_4`, `oq_6`).
   - A value that an operand makes moves once into the result (`oo_7`). As the
     left operand of another `or` it does so before its own test (`oo_5`,
     `oo_16`), and a conditional value moves once more (`oq_8`).
   - The left operand dies right after its test when it is not the result, before
     the right one is made (`oo_5`, `op_13`). A variable not chosen
     dies there too (`oo_3`), when nothing uses it later.
   - An operand that converts to the type of the other, such as an `Optional`,
     moves once more (`op_1` to `op_4`, `oo_15`).
   - A variable that is chosen and lives on must have an implicit copy, or it is
     `implicitCopy` (`oq_11`).

## Syntax

`if` … `else` binds more loosely than every operator, `not`, `and` and `or`
included: `1 if c else b == 2` compares inside the second arm (`sy_eq`,
`sy_prec_or`, `sy_and_arm`). It binds tighter than the comma of a tuple:
`var a, b = 1 if c else 2, 3` unpacks two elements (`sy_tuple_tail`). A
conditional may be the second arm of another with no parentheses, which
nests to the right (`ev_chain`). In the condition or the first arm it needs
them (`cd_ternary_cond`, `tn_nest3b`). It may be a statement of its own
(`pd_stmt*`).

The parts may be on several lines without parentheses. `else` may start a
line at the indentation of the statement; `if` may start one only where it
is indented further (`nl_*`).

These are syntax errors, which have no class, so they are listed here and
not recorded; the parser's tests take them in step 4.

| Program | The compiler's error |
|---|---|
| `print(1 if c)` | expected 'else' clause in ternary; add 'else' and the false branch |
| `1 if c if c else c else 2` | the same, at the inner `if` |
| `print(1 if c else)`, `print(1 if else 2)` | unexpected token in expression |
| `(x = 2) if c else (x = 3)` | expected ')' in parenthesized expression |
| `var x = 1`, then `if c else 2` on a line of the same indentation | expected ':' after 'if' condition |
| `var x = 1 if c` as the last line of an `if` body, then its `else:` | unexpected token in expression, at the `:` |

## Probes

Most programs share their setup through a template, as
`scripts/conformance_cases.py` describes. In them `T` can be copied, and its
copy adds 100 to the number it prints; `M` only moves; `V` copies as `T`
does, and its move initializer adds 10; `B` is copied bit by bit. Each
function runs with `c` true, then false.

- `ev_`, `cd_`, `sy_`, `nl_`: evaluation, conditions, syntax and lines.
- `tw_A_B`: the type of a conditional with arms of kinds A and B, named by
  the compiler's message for storing it into `W`, which nothing converts
  to. `te_E_A_B` stores it in a variable of type E. `i`, `f`, `s`, `b`, `N`
  are the literals `1`, `2.5`, `"a"`, `True` and `None`; `vi`, `vf`, `v8`,
  `v16`, `vs`, `vb`, `vo`, `vl`, `vt` variables of type `Int`, `Float64`,
  `Int8`, `Int16`, `String`, `Bool`, `Optional[Int]`, `List[Int]` and
  `Tuple[Int, Int]`; `l`, `L`, `fl` the literals `[1, 2]`, `[]`, `[1.5]`;
  `t`, `ft` tuple literals; `C` a struct that an `Int` and a `D` convert to.
  `tr_*` are random nestings of these. `lt_*` have two literals of one
  kind, in `ternary-types/`.
- `tn_`, `tc_`: types with nothing expected, and what each context expects.
- `pu_AB`: `use`, a `var` and `take` of a conditional with arms of kinds A
  and B; `pc_AB` passes it `mut`. The kinds: `x` a variable, `f` a field,
  `e` an element, `r` a `ref` binding, `c` a call that returns a reference,
  `v` a call that returns a value, `o`, `m`, `w` a `read`, `mut` and `var`
  parameter, `n` a nested conditional, `t` an element of a tuple, `g` a
  late getter, `q` a variable in parentheses. `px_`, `pt_`, `pm_` borrow,
  take and change one with the transfers `X` (`x^`), `F` (a field) and `O`
  (a `read` parameter).
- `pl_`, `pi_`, `pr_`, `pf_`, `pd_`, `ps_`: other places and values; `mx_`,
  `vv_`, `mm_`: mixed arms, two values, and `M`.
- `mv_ARMS_DEST`, `mq_`, `mn_`, `so_`: the moves of `V`, and of a
  register-passable struct; `bc_`, `co_`: bit copies and types without an
  implicit copy; `cv_`: where conversions run.
- `oo_`, `ax_`, `iv_`, `as_`: the order of operands, exclusivity,
  invalidation and assignments; `ra_`, `te_NAME`: raising, and deaths.
- `dc_`: literal conditions; `er_`: two errors; `op_NAME`: operators.
- `oo_N`, `op_N`, `oq_N`: `or` and `and` on structs (`either*.cases.json`).
- `r_SEED_N`: random functions of 2 to 4 statements over nested
  conditionals, run on all four values of two conditions.

## How the rule was tested

A script applies rules 1 to 6 to random programs. It was written after the
hand-written probes. On its first 40 random functions it was right on 36;
the other four were assignments to a variable that an arm names, and gave
the last point of rule 5. It then predicted every line of 110 new functions
and the four again. A second script applies rule 2 to random nestings of
typed arms in five contexts: it named the type or the error of 600 out of
600. It missed one point, which the model's own tests found later: the
nestings repeated one literal of each kind, so no arms were two literals of
different values. The `lt_*` probes added that case. The recorded `r_*` and `tr_*` are samples of both. The scripts are in
the project files under `ternary/`. Rules 7 to 9 rest on the hand-written
probes alone.

## The model

The model follows this rule. Of the 892 probes here and in
`ternary-types/`, it misses those that `behind.json` lists:

- `or` on what two calls' references refer to: the model copies nothing
  (`op_6`, #1594).
- `h.a = h.a or h.b`: the model makes the copy first and moves it into the
  field, and the compiler copies into the field (`op_14`, #1594).
- `Int("1")` in the branch of a `comptime if` that is not chosen is `ambiguousCall` too (`kn_j9`, #1329).
- `for x, s[1] in …`, whose target may only be names: the model reports the type first (`su_a6`, #1329).
