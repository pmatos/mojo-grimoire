# Feature: a transfer of a call's value, or of a part of it

Part of the features of #1594 and #1599
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): what `^` does
after a call, as in `make()^`, and after a field of its value, as in `make().part^`.

## Rule

1. **`make()^` is `make()`**: the value is in a temporary already, and an argument, an
   operand, `ref`, `return`, `_ =` and a loop take it as they would without `^`
   (`vt_w_`; each probe `NAME_0` is `NAME` without `^`).
2. **Only a variable that is given the value shows a difference**: `var x = make()`
   builds the value in `x`, while `var x = make()^` and `x = make()^` move it there once
   more (`vt_w_two`, `vt_w_asg`, `vt_v4`, `vt_v8`, `vt_v9`). Several `^` are one.
3. **A subscript is such a call when the struct has a getter that returns a value and no
   setter** (`vt_q_`, `vt_g_`). With a setter, or a getter that returns a reference,
   `s[i]^` is `transferFromElement` (`vt_s_`, `vt_r_`).
4. **Where a value is borrowed, `^` on a field of a call's value changes nothing.**
   `make().part^` is the field, and the temporary that holds the value dies whole
   where it would without `^`: a `read` parameter (`vt_deep_rd`, `vt_rs_s`), a method
   that reads (`vt_get`, `vt_copy`), a member (`vt_fld`), `print` (`vt_pr_`), `ref`
   (`vt_ref`), `_ =` (`vt_disc`) and a line of its own (`vt_stmt`).
5. **Where a value is taken from a field, the program is rejected**: the temporary would
   be left in part (`partiallyDestroyed`). This holds for a `var` parameter
   (`vt_one_va`, `vt_s2_vs`), a `var self` (`vt_eat`), a variable, even one that nothing
   reads (`vt_var_s`, `vt_unread`), an assignment (`vt_asg`), a constructor (`vt_ctor`),
   a list literal (`vt_litt`) and the iterable of a loop (`vt_iter`).
6. **A field that is copied bit by bit is just read** in both places (`vt_ti_vi`,
   `vt_deep_vi`, `vt_var_i`).
7. **A temporary may not be changed** through `^` either (`vt_mu_t`, `vt_bump`,
   `vt_w_mu`).
8. **An element is no field**: of a tuple, an Optional, a list or an array it has no
   origin of its own, so `^` is `transferFromElement` (`vt_tup_`, `vt_opt_`, `vt_l`).
   So is `^` on a literal (`vt_v14`, `vt_v21`).

## Probes

The templates have a struct `T` that prints when it is made, copied, moved and
destroyed, structs that hold one, and functions that return them.

## Status

The model agrees with 133 of the 135 probes. The others are in `behind.json`: `^` on
what an Optional holds is rejected with another error (`vt_opt_sub`), and on a list
literal it is outside the subset (`vt_v21`).
