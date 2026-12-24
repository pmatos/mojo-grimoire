# Feature: chained comparisons

Part of the small forms, a feature of the rule loop (#1819)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)),
beside [loop-else](../loop-else/README.md) and
[small-forms](../small-forms/README.md). It builds on
[operand order](../operand-order/README.md),
[destruction](../destruction/README.md) and
[in-operator](../in-operator/README.md), which says what `in` means.

## Rule

This rule explains the recorded result of every probe in this folder. A
program written from it predicts the printed lines of 400 of 400 random
chains of two to five operands, of which 25 are recorded (`r_*`).

1. **Meaning.** `a < b < c` compares neighbours from left to right and stops
   at the first comparison that is false: `a < b and b < c`, with `b`
   evaluated once. An operand after the stop is not evaluated (`c_true`,
   `c_false1`, `c_four_stop`, `c_raises_skip`).
   - The operators `<`, `<=`, `>`, `>=`, `==`, `!=`, `in`, `not in`, `is`
     and `is not` chain with each other, looser than arithmetic and tighter
     than `not` and `and` (`c_mixed`, `c_arith`, `c_not`, `d_in`,
     `y_in_third`).
   - Parentheses end a chain: `(a == b) == c` compares a `Bool` with `c`
     (`c_paren_l`, `c_paren_r`).
   - `not` as the right operand of a comparison takes the comparisons after it:
     `a == not b < c` is `a == (not b < c)` (`n_lt_not`, `n_lt_not2`).
2. **One comparison at a time.** Each comparison is an operation of its own,
   by the five steps of operand order. In `a < b < c < d`, `a` and `b` are
   evaluated and compared, then `c` is evaluated and compared with `b`, then
   `d`. What only one comparison used dies right after it (`c_owner4`), and
   a value that the rest of the chain needs dies where the chain stops
   (`o_five_stop3`), all in the order of the destruction rule.
3. **The second operand** becomes a value of its own right after the first
   comparison, even when that one is false (`d_stop_var`):
   - a value, such as a call's result, stays as it is (`c_owner`);
   - a variable at its last use moves (`c_owner_vars`), and any other place
     is copied (`c_owner_vars_later`, `h_field_mid_last`, `d_ref_mid`), so
     its type must be `ImplicitlyCopyable`, wherever it is used last
     (`implicitCopy`, `c_moveonly_var`, `c_list_eq`);
   - `b^` is neither moved nor copied (`c_owner_move`, `c_moveonly_varmove`,
     `d_cond_move_mid`).

   A comparison may take its right operand `var`. It then copies a place, for
   each comparison that reads it (`v_places`, `b_places`), but a call's result,
   or `b^`, moves into the first comparison, and the second one is an
   `uninitializedUse` (`v_temp`, `v_moveb`, `g_varother`), also for a type that
   cannot be copied (`m_temps`, `m_moves`). The last operand is read once, so it
   may be any of them (`v_movelast`).

   So a change that a later operand makes to it is not seen:
   `1 < n < inc(n)` compares the old `n` (`q_int_change_b`), and it may
   invalidate a reference (`q_ref_inval_b`).
4. **Later operands** are borrowed by both their comparisons, never copied
   (`d_four_vars_later`, `q_mo_c_later`). A change between the two is seen
   (`q_int_change_c`), and a reference that it invalidates is
   `invalidatedReference` (`q_ref_inval_c`).
5. **A late getter** in the middle runs again for the second comparison, with
   the index that it had: `0 < g[1] < 9` calls the getter twice
   (`d_mid_getter`, `f_get_effect`, `f_get_index_call`, `q_getters5`).
   A getter with no setter runs once (`f_get_noset`). `__getattr__` follows
   the same rule: twice when the struct has a `__setattr__`, else once
   (`q_attr_getset`, `f_attr_get`).
6. **The result** is what the last comparison that ran gave, so it need not be
   a `Bool` (`g_int_res`, `g_trivial_res`).
   - Every comparison but the last needs a truth value, a `__bool__`
     (`missingMethod`, `g_trivial_nobool`).
   - The comparisons must all give the same type
     (`g_int_bool_res`, `c_nonbool_mixed`), one that is register-passable
     (`c_nonbool`). A pair alone has neither limit (`c_nonbool_two`).
7. **Types.** Each pair is checked as it would be alone, with the operand's own
   type: a number literal in the middle keeps its literal type and converts
   for each neighbour (`g_lit_mid_two_types2`, `q_mixed_u8`). The exception
   is a list literal as the second operand, which becomes an array and then
   does not compare with a list (`typeMismatch`, `g_listlit_mid`, `l_mid`,
   `l_first_two`), while the same literal later does (`q_list_c2`). An array
   compares with it (`l_mid_arr`), and `[]` has no type there (`l_empty`).
8. **Which error is first.** The pairs from left to right, each with its
   operands, the copy of the second operand before the third is looked at
   (`y_err_copy_vs_type`), then the types of the results
   (`y_err_resulttype_vs_unknown`).

9. **When compiled.** A chain in which every comparison is one of literals is a
   constant, as each of them is, so an `if` on it has one path
   (`ct_dead_ret`, `k_false_last`, `k_floats`). With any other operand it is none,
   even when an earlier comparison is false (`k_f_then_call`, `k_var_first`).
   In a `where`, a `comptime if` and a `comptime assert` a chain claims what
   `and` makes of its comparisons: `0 < n < 5` proves `0 < n`, `5 > n > 0` and
   `0 < n and n < 5`, and each of these pairs proves it (`ct_w_*`, `ct_i_*`).

`a is b` is `a.__is__(b)`, and `a is not b` is `a.__isnot__(b)`, a method of
its own rather than the negation of the first (`missingMethod` without it,
`is_isnot_struct`). Both give what the method returns (`is_isnot_nobool`).
They borrow both sides (`is_is_order`). `None` has neither, so it stands only
on the right (`is_none_order`).

## Where the compiler is likely wrong

The manual says that the middle value "is evaluated once, not twice", and that
all these operators combine in one chain. The recorded results below go
against it, and have draft reports or one of someone else's (#177):

- Rule 3, the copy of the second operand: modular/modular#7667, which Modular
  confirmed as a bug on 2026-11-26. Later operands show the fixed behaviour
  (rule 4).
- Rule 5, the getter that runs twice.
- A first comparison whose method can raise is rejected as "comparison result
  types of chained comparison must match", though the types are equal
  (`g_raising_lt`, `q_raise_first`, `b_ref_raise`). A later one is accepted
  (`q_raise_second`), and so is `and` (`q_raise_and`).
- After the first comparison, `is not x` is read as `is (not x)`
  (`n_isnot_second_bool`, `n_opt_isnot`), and `not in` is a syntax error
  (`d_notin` in `tests/parse`). As the first operator both work (`n_isnot_chain`).

All of them are the same at every optimization level, so the model follows the
compiler, as for the other behaviours that only look wrong.

## Probes

`T` can be copied and `M` cannot; both print when they are made, copied,
compared and destroyed. `e` prints its argument and returns it, `mk` makes a
`T`, `idt` returns a reference, and `G` and `GT` have late getters. `c_*` are
the forms alone, `d_*`, `h_*` and `o_*` the places and the order of deaths,
`f_*` and `q_*` getters and longer chains, `g_*` types and results, `n_*`
`is not` and `not in`, `s_*` literals, and `y_*` the order of errors and other
uses. `is_*` are `is` and `is not` alone. `v_*`, `w_*` and `b_*` take the right
operand, `self` or both `var`, `m_*` and `mw_*` do so for a type that only moves,
`r_places` and those named alike borrow both, and `l_*` have a list literal. `k_*` are chains known when compiled,
and `ct_*` those of compile-time code.

## Status

The model follows the rule, and gives the predicted lines for 2,000 of 2,000
more random chains. `behind.json` lists the probes on which it is behind, for
what it lacks elsewhere:

- `__getattr__` (`f_attr_get`, `q_attr_getset`), and nested functions
  (`h_mid_changes_place`, `q_ref_c_change`, #937);
- a comparison that takes `self` as `var` moves a variable into it when its right
  operand is an element or a `ref`, also outside a chain (`b_elem`, `b_ref`,
  `w_elem`, `w_ref`);
- the first error of a comparison on an unknown type parameter (`y_generic`).

Three syntax errors of a later `not in` are in `tests/parse/small_forms.cases.json`,
with the line that the compiler reports.
