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
   `mp_nested_new`, `av_other_elem`).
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

## Status

The model agrees with 178 of the 192 probes. The other 14 are in
`behind.json`, by cause:

- Rule 4, the last use of `p` as the argument of a `var` parameter: the model
  moves nothing out of a variable, and copies a field (`av_own_call`,
  `mp_own_copy`, `oc_id_l`, `oc_field_l`).
- Rule 5, the first value of a variable declared without one (`rs_uninit`,
  `ru_twice`, `ru_out`).
- Rule 8 (#1593), the order after the call: what the statement or a later one
  replaces dies before the result moves to its place or is discarded, and the
  model destroys it after that (`rd_assign`, `rd_elem`, `rd_stmt`, and the same
  for a `mut` parameter, `rd_mut_assign`, `rd_mut_elem`, `rd_mut_stmt`).
- A conditional value is made before the index of the target is evaluated
  (`av_ternary`, #1753).
