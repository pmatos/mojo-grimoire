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
   So is `^` on a literal in brackets or braces (`vt_v14`, `vt_v21`, `r_*`, `s_*`),
   an empty one too, whatever type is expected (`em_*`).
9. **A tuple stands for places when each element is one that may change**: a variable,
   a field, an element, also of a tuple (`u_l`), what a call returns as a reference to such a
   place (`u_p`), a `mut` or `var` parameter, or such a tuple (`t_y`). Then `(x, y)^`, and `()^`
   too, is `transferFromElement`. With any other element, such as a constant, a call that
   returns a value, a
   `read` parameter or the variable of a loop that borrows, the tuple is a value, and `^`
   changes nothing. This is the line that [argument-order](../argument-order/README.md),
   rule 2, draws too.
10. **A part of a literal is a part of a temporary too**: `[x^][0].n` builds the list, and `x`
   is uninitialized from then on, in the same statement and after it (`vt_held_*`).
   A list made of another value, `List[T](xs)[0].n`, is held so too, and dies where the value of a
   call would (`vt_made_*`).

## Probes

The templates have a struct `T` that prints when it is made, copied, moved and
destroyed, structs that hold one, and functions that return them. `literals` puts `^`
after lists, sets, dictionaries, tuples and texts, wherever a value can stand.
`held` reads parts of literals, and the variable that was moved into one (`_u`), and `made` parts of `List[T](…)`.

## Status

The model agrees with all 302 probes.
