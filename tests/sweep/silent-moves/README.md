# Feature: moves that are not made

A part of the feature "copy, move or borrow" (#1594)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): when the
move initializer runs for a value that moves at a last use, or that a call which may raise
returns. Which last uses move is in [transfers](../transfers/README.md), and what
`T(copy=x)` does in [made-copies](../made-copies/README.md).

## Rule

1. **`var y = x` can move nothing.** When `x` moves there at its last use, `y` may
   be only another name for the value of `x`, and no move initializer runs. `x` is a
   variable, a parameter or a field (`s_loc2`, `c_ret`, `c_field`, `h_fld_def`). The same
   goes for `var y: T = x`, for `var y = T(copy=x)` and for the first assignment to a
   variable declared with no value (`d_typed`, `c_kw`, `d_late`). `x^` always moves
   (`s_move`, `c_xfer2`), and so does what replaces another value (`c_asg`, `s_asg`).

   This takes four things. Where one is missing, the value moves.

   - **Every use of `y` is a use of the whole**: a copy, a move at its last use, an
     argument that the parameter reads or owns, a method that reads or owns
     `self` (`d_rd`, `c_param2`, `e_two`, `e_get`). A field of `y`, an argument for
     a `mut` or `ref` parameter, `y^`, `ref r = y`, `print(y)` and a call whose
     result refers to `y` are not (`c_read`, `d_mut`, `c_xfer`, `d_refdecl`, `e_print`,
     `e_same`).
   - **The uses of `y` stand in one line with the declaration.** Before a use, and
     among the operands of the operation that uses `y`, there is

     - no branch, no loop, no conditional value, and no `and` or `or`
       (`f_ifb`, `f_forb`, `f_tern_between`, `f_and_between`);
     - no call that may raise (`b_minraise`, `f_same_stmt`, `q_arg_raise_after2`);
     - no call that returns a reference, but for one that returns a view
       (`b_refc`, `b_optv`, `b_span`);
     - no element of a list, an array or a tuple read or written (`b_tl`,
       `b_tset`, `b_tsub`, `b_arrs`);
     - no use of a `ref` variable (`m_refmid`, `n_passref`). A `mut` or `ref`
       parameter does no harm (`m_parammut`, `m_paramref`).

     What follows the last use of `y` does no harm either (`f_useraise`, `m_after`).
   - **`x` and `y` are not assigned again too early**: `x` not before the last
     use of `y`, and `y` not at all (`c_xreasg`, `e_x_after`, `e_y_after`). When `x` is a
     field, the variable that holds it is not named before then (`h_fld_mid`, `q_fld_set`).
   - **`x` is no element of a loop over a container**, nor a variable that took or
     copied the whole of one (`f_forvar`, `n_loopthree`). A field of the element, or
     a copy made by a call, is a value like any other (`n_loopfield`, `n_loopcopy`,
     `n_loopfn`).

2. **The result of a call that may raise** is built in the variable when something after the
   declaration, in the same block, names or assigns the variable in line (`o_part`, `o_if`,
   `p_andl`, `p_ifafter`, `t_lineif`, `p_unread_asg`). Not in line are a branch, a loop and its
   condition, the right side of an `and` or `or`, and a value that a condition chooses. A
   condition that chooses between two places names both (`pc_pick*`). When
   only those name the variable, or nothing does, the value is built elsewhere and moves in
   (`p_andr`, `p_whilec`, `p_for1`, `p_tern`, `t_nestedonly_twice`, `o_unread`). What else
   stands there does not matter, nor how the variable is used (`o_raise`, `o_mut`). A value that replaces another one moves
   (`o_reasg2`), and one that a field takes does too (`o_field`).

3. **Beside a reference, a value moves twice into a parameter.** A variable that moves
   at its last use into a parameter that owns it moves into a temporary first when a
   later operand, or an earlier one that is not owned, is read through a reference
   (`r_ownrd`, `r_rdown`). Read through a reference are

   - a `ref` variable and a part of it, a number too (`r_part`, `r_refint`);
   - in the body of a closure, a variable that it captured by `imm`, `mut` or `ref`, or
     through another closure (`r_closclos`, `captures_*`). A closure that is made beside such a name moves what it
     copies for `var y` first (`r_closref`);
   - an element of a list, a tuple or a dictionary (`r_el`, `s_tuple`, `s_dict`);
   - what a pointer points to, and what a call returns by reference (`s_ptr`, `r_same`,
     `s_opt`).

   A parameter, whatever its convention, a field of a variable, and a value that is made
   before the call are not (`r_refp`, `r_mutp`, `s_field`, `r_expr`, `r_nest`).

4. **A type that is not `Deinitable` does not move at a last use.** The value is copied,
   and as nothing destroys `x` then, the program is rejected (`x_opt_*`).

5. **A `ref` variable holds what it refers into.** While an operand that names `r` is still to be
   read, `x` neither moves nor dies, where `ref r = x`, or `r` refers into a part of `x`, through a
   call or through another `ref` variable too (`rg_whole`, `rg_el`, `rg_call`, `rg_chain`). So
   `own2(x, r)` copies `x` twice. Another field than the one that `r` refers to is free
   (`fl_ref_u` in [transfers](../transfers/README.md)). A copy through `r` counts as one of `x`: when it is the last
   use, `x` dies right after it, before the next argument is copied (`rh_first`, `rh_two`), and
   `x` may move after it, as in `own2(r, x)` (`rg_whole_rev`).

An assignment that takes its own target, `a = own(a)`, is rule 4 of
[assigned-values](../assigned-values/README.md).

## Probes

`uses` holds the uses of `y`, `line` what stands between, `sources` where `x`
comes from, `raised` rule 2, `beside` rule 3, `undeinitable` rule 4 and `beside_ref` rule 5.

## Left

The model agrees with 586 of the 589 probes. `behind.json` lists the others, by cause:

- A loop over an owned array moves the elements that it has given away once more, a likely
  compiler bug ([record](../../../docs/conformance/compiler-bugs/issue-2060-array-owned-loop.json),
  #177; `f_forvar`, `k_forself2`, `m_forvarc`).
