# Feature: where an assignment builds its value

A part of the feature "copy, move or borrow" (#1594)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): how
often `p = e` finds the place `p`, whether the value of `e` is built in `p`
or moves there, and when that happens among the deaths of the statement.
Which copies there are is in [transfers](../transfers/README.md), when an old
value dies in [destruction](../destruction/README.md), and the order of the
operands in [operand-order](../operand-order/README.md).

## Rule

This rule explains the recorded result of every probe in this folder. The
first hypothesis was that only a value taken out of a place, `p = t^`, moves
into `p`, and that every other value is built there. The probes where `e`
reads `p` (`av_same_*`, `mp_*`) and those whose call can raise (`rs_*`) broke
it.

1. **The target is found once**, its indices before the value:
   `l[ix(0)] = t^` runs `ix` once (`av_own_var`, `av_copy_last`,
   `av_list_move`, `av_str_move`, `av_nested_index`), and an index that the
   value changes later keeps its old value (`av_index_changes`,
   `av_var_index`).
2. **A value taken out of a place moves in**: by `t^` or by a variable's last
   use (`av_own_var`, `av_copy_last`, `av_loop`, `mp_local_last`). The old
   value dies before the move.
3. **A value that `e` makes is built in `p`**, with no move, when the old
   value of `p` is gone by then (`av_own_new`, `av_var_new`, `av_same_n`,
   `mp_nested_new`, `av_other_elem`). It is so too for a field of what a call, a getter or
   `ref r` refers to: in `f(h).t = mk(3)` the old value of `h.t` dies after `f(h)` and before
   `mk(3)` (`sr_fn_field`, `sr_get_field`, `sr_me_field`, `sr_ref_field`).
4. **It is built apart and moves into `p`** when the operation at the top of
   `e` ran while `p` held its value:
   - it reads `p`, or something that may lie in the same list, where it is:
     `a = f(a)`, `a = a.copy()`, `l[0] = l[1]`, `h.k = f(h.k)`
     (`av_same_elem`, `av_same_call`, `av_arr_elem`, `av_var_call`,
     `av_field_same`, `od_op`, `mp_pair`, `av_ref_elem`, `av_for_ref`). When only an
     operation inside `e` reads `p`, as in `a = K(f(a).n)`, rule 3 holds
     (`mp_nested_new`);
   - `p^` is an argument or the receiver of it: `a = f(a^)`, `a = a^.next()`
     (`mp_own`, `oc_t`, `oc_field`, `oc_struct`, `od_*`). When `p` goes to a
     `var` parameter by its last use, without `^`, the argument moves out of
     `p` first, and the result is built in `p` (`oc_id_l`, `oc_field_l`,
     `av_own_call`, `mp_own_copy`).
5. **The result of a call that may raise is built apart too**, whatever it
   reads, and moves in once it is there: a function, a method, an initializer
   or a function value declared `raises` (`rs_other`, `rs_method`, `rs_init`,
   `rs_field`, `rs_elem`, `rs_unused`), in a `try` or not (`rs_try*`). One
   inside another operation does not count (`rs_nested`, `rs_arg`). The first
   value of a variable that was declared without one is built in it when it is
   assigned in the same block (`rs_uninit`, `ru_twice`, `ru_out`), and moves
   in from a block inside (`ru_if`, `ru_loop`, `ru_try`).
6. **The move comes last.** When a value is built apart, everything that the
   statement destroys dies first, in the order that it dies in without the
   move, and then the value moves in (`ru_order*`, `ru_elem_*`, `rs_elem`).
7. **`p = p`**, with or without `^`, moves the value of a variable or a field
   out and back: nothing is copied or destroyed (`ss_var`, `ss_t`,
   `ss_field`, `ss_mut`, `ss_struct`, `ss_loop`), also when nothing reads it
   later (`ss_var_unread`). An element is copied as in rule 4 (`ss_elem`).
8. **A call that may raise keeps what its caller would get back.** The old
   value of a `mut` parameter, or of a field of a variable, that the function
   replaces only later is still needed if the call raises, so it dies after
   the call, not before it (`rd_*`, `rs_mut`, `rs_mut_field`, `rs_field`).
   That holds for every statement with such a call, not only for assignments
   (`rd_stmt`, `rd_var`). The call may read that value itself. In
   `a = f(a)`, `a` keeps its value while `f` runs when any part of it is read
   after an error, by the handler, a cleanup, the caller or a later statement:
   a `var` parameter then gets a copy, not `a` itself (`ko_after_*`,
   `ko_handler_*`, `ko_finally_*`, `ko_mut_*`, `ko_part`, `ko_int*`). When
   nothing reads it after an error, `a` moves there (`ko_unread_*`,
   `ko_again_*`). A field is always copied, since its variable must die whole
   (`ko_field*`, `ko_out_*`).

9. **A call that returns a reference** gives `p` a copy of what it refers to.
   What the reference cannot refer to, by the origins of its type, is done
   with once the call is: the values that the statement uses last die before
   the copy, the last declared first. So does the old value of `p` when only
   the call reads it (`rr_g_by_*`, `rr_g_m_h_l`, `rr_g_m_tmp_l`, `rr_h_decl`);
   an old field dies after the variables (`rr_i_fB_*`), and so does an old element
   (`rr_i_eB_*`). The copy is then built in `p`, with no move, also
   when the call may raise (`rr_i_rh_l`) or takes `p^` (`rr_i_tk_l`), and it is
   not made when nothing reads it (`rr_g_m_h_d`).
   What the reference may refer to dies after the copy. When `p` is part of
   that, the copy is built apart: it is made, then these values die, the old
   `p` among the variables in the same order, and then the copy moves in
   (`rr_g_ay_*`, `rr_g_m_two_l`, `rr_i_fA_*`, `rr_i_eA_*`), even when nothing
   reads it later (`rr_g_m_one_d`, `rr_e_loop`). `_ = f(z, y)` and
   `var a = f(z, y)` have the same two groups (`rr_h_disc`, `rr_h_declu`), and so
   has an element of a list literal (`rr_j_*`). A call that is a statement of its
   own reads no reference: there all die in one order (`rr_k_x_*`). So they do
   where a call gives what `ref r` names, which copies nothing (`rf_*_ref*_d`).
   A type whose copy copies bits, with no copy initializer and not passed in
   registers, differs when `p` is part of what the reference may refer to. The
   copy is then made last, in `p`, with no move: first die the values declared
   after `p` that the reference cannot refer to, then the old `p`, and after the
   copy all the others (`rb_g_ay_*`, `rb_g_m_two_l`, `rb_i_fA*`, `rb_i_eA*`). If
   the reference does refer to `p`, as in `x = same(x)`, the compiled program
   so copies a value that is destroyed already, and prints another number on
   each run: a compiler bug (D-0012). No probe records that.

10. **A field that every way assigns before it is read dies at its own last
   use.** `u.u` dies before the statement whose ways all assign it, here before
   the `while True` or the `match` (`pm_*`, `wp_*`, `wq_*`). The body of a
   `while True` counts as run. A way that leaves it by `break` or `return`
   before the assignment does not assign, so the old value lives until the ways
   part (`wb_break_*`, `wb_ret_before`). A way that starts the loop again does
   not count, since it comes to the assignment later (`co_8`, `wp_4`). A `match`
   counts when each case assigns, else the value dies on the way to the cases
   that do (`wb_match_*`). When a variable is read only on the way out of a `while
   True`, the compiler sometimes destroys it whenever the loop starts again and then reads
   it, a likely bug (`co_4`, `co_6`, `co_9`, `wb_continue_before`, #177).

80 random programs with such assignments to variables, fields and elements,
in branches, loops and `mut` parameters, gave rules 5 and 7. Before
rule 8 was in the model, 73 of them agreed. The others show rule 8, and a new
value that nothing reads, which dies before the arguments of its call (#1592).

## Probes

Every program has the structs of `assigned.template`: `O`, which only moves,
`K`, whose copy adds 100 to its number, both with initializers and a
destructor that print, `H`, with one field of each, and `ix(i)`, which prints
`i` and gives it. The operation comes after the line `--`.

- `av_*`: an assignment to an element, a variable or a field, from each kind
  of value.
- `mp_*`: an assignment to a `mut` parameter.
- `oc_*`, `od_*`: the old value given to an owning parameter or receiver.
- `rs_*`: a call that may raise. `ru_*`: the same for a variable declared
  without a value, and with several arguments that die.
- `rd_*`: what is replaced after a call that may raise.
- `ko_*`: a call that may raise and reads what it replaces.
- `ss_*`: a place assigned to itself.
- `rr_*`: a call that returns a reference, with the structs and functions of
  `refs.template`: `W` prints no moves, `Q` is register-passable and `M` prints
  its copies and moves. `mh(z, x)` refers to `z`, and `m2(z, x)` to either.
- `rb_*`: the same programs with types whose copy copies bits
  (`bits.template`).
- `pm_*`, `wp_*`, `wq_*`, `wb_*`, `co_*`: a field assigned in a branch, a
  case or a loop (`first_turn.template`).
- `rf_*`: `ref r = f(p, l)`, `_ = f(p, l)` and `f(p, l)` with a parameter
  `var p` and with a variable (`binds.template`).
- `sr_*`: a store through what a call, a method, a getter or `ref r` refers to, to the
  whole value or to a field of it (`through.template`).

## Status

The model agrees with 643 of the 650 probes. The other 7 are in
`behind.json`, by cause:

- A value that a `while True` destroys each time it starts again, and then reads: the
  likely bug of rule 10 (`co_4`, `co_6`, `co_9`, `wb_continue_before`, #177).
- A field that is assigned after a `continue`, in a variable read after the loop, dies
  before the loop. The model destroys it in the loop (`co_8`, #2501).
- `ref r` of a part of what a call returns, or of a call with a temporary
  beside the last use of a `var` parameter, when nothing reads `r`: the two die
  in the other order (`rf_p_ref_field_d`, `rf_p_ref_tmp_d`, #2501).
