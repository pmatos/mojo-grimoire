# Feature: leaving through a `finally`

Probes of #1460, a part of the feature of #1593, raising as a path out
([raising](../raising/README.md)), in the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
They ask what a `finally` does to a `return`, a `break` or a `continue`
that leaves its `try`, above all when the cleanup reads, assigns or moves
the variable that the `return` names. The rule builds on when a value is
destroyed ([destruction](../destruction/README.md), #1592) and when a copy
is a move ([transfers](../transfers/README.md), #1594).

## Rule

This rule explains the recorded result of every probe in this folder
(steps 1 to 3 of the loop).

1. **The cleanup is a part of each way out.** The body of a `try` can end
   normally, or leave by a `return`, a `break`, a `continue` or an error.
   Each of these ways runs the cleanup and then goes on to where it was
   going: out of the function, to the loop, to the code after the `try`,
   to a handler, or to the cleanup of the next `finally` around it
   (`h_nested_*`, `j_*_nested`). It is as if the cleanup were written at
   the end of each way. So a value dies after its last use *on that way*,
   and two ways through one cleanup may destroy different values in it
   (`d_after_reads*`, `e_error_after_last_use`, `e_return_after_last_use`,
   `e_no_normal_end`).

2. **The value of a `return` is made before the cleanup.** Changing the
   variable in the cleanup does not change the result (`p_changed*`,
   `p_evaluated_first_list`). `return x` needs a type that can be copied
   implicitly, or it gives `implicitCopy`, as it does with no `finally`
   (`v_mo_x_*`). What it then does follows the rule for a last use, with the
   cleanup counted among the later uses:
   - the cleanup reads `x`: `return x` copies, and `x` dies in the cleanup
     (`v_*_u`, `v_*_t`);
   - the cleanup does not use `x`, or assigns it before it reads it:
     `return x` is the last use, so it moves `x`, or copies its bits and
     destroys `x` before the cleanup (`v_*_n`, `v_*_a`);
   - `return x^` moves in every case, and a cleanup that then reads `x`
     gives `uninitializedUse` (`v_*T_u`). An `Int` and a `Bool` are still
     there after `^`.

   What is left in `h` after `return h.t` dies before the cleanup when the
   cleanup does not use it (`v_*_f_n`).

3. **The flow checks follow each way.** A variable is initialized in the
   cleanup of a `return` when it is initialized at the `return`, whatever
   the body does after it (`c_*`). A `return x` that must copy is judged
   before the cleanup is (`c_order_*`). A parameter that must hold a value when the
   function returns, such as `mut` parameters and the `self` of an
   initializer, may be filled by the cleanup (`c_mut_*`, `c_init_self_*`).

4. **A cleanup that leaves by itself wins.** If the cleanup returns,
   raises, breaks or continues, the way that entered it is dropped, and
   the value that it carried dies (`s_*`, `j_*_cancels_*`).
   - A value that no way through the cleanup can deliver is dead once made:
     it dies before the cleanup. If the `return` would only copy a place, the
     copy is not made, though its type must still be copyable
     (`s_dead_*`).
   - If only a branch of the cleanup leaves, the value dies at the start of
     that branch (`s_return_branch`, `s_break_branch_cancels_own`).
   - If a call in the cleanup raises, the value dies first, before the
     variables of the function (`s_raise_*`, `s_locals_and_result`,
     `s_params_and_result`).

5. **Handlers.** A value that only a handler reads dies after the last
   operation that can raise on the way to it, so a `return` that no such
   operation follows does not keep it alive (`e_handler_value_*`,
   `e_outer_handler_value`, `e_handler_of_quiet_body`).

6. **A `deinit` parameter** dies field by field on each way that leaves the
   function, after its last use on that way (`q_deinit_*`).

7. **A returned reference** names its place before the cleanup runs. The
   cleanup may still read and change what it points to (`r_*`).

## Probes

- `v_KIND_SOURCE_CLEANUP`: `return` of one place inside a `try`, 248
  programs, every combination that is a program.
  - KIND is the type: `in` `Int`, `bo` `Bool`, `st` `String`, `ls` a list,
    `tr` a struct with no destructor, `ic` a struct with one, `cc` a struct
    with a copy initializer that prints, `rp` a register-passable struct,
    `mo` a struct that only moves.
  - SOURCE is the place: `x` a local, `v` a `var` parameter, `r` a borrowed
    and `m` a `mut` parameter, `f` a field, `e` an element of a list, `b` a
    `ref` binding. A `T` after it means `^`.
  - CLEANUP is what the `finally` does with the place: `n` nothing, `u`
    reads it, `a` assigns it and then reads it, `t` moves it with `^`.
- `d_*`: when the other values of the function die on the way out.
- `h_*`: where the `return` stands: in a branch, an `else`, a handler, or
  nested `try` statements.
- `l_*`: loops around and inside the `try`.
- `j_*`: `break` and `continue` through a cleanup, or in one.
- `s_*`: a cleanup that leaves by itself, or raises, with a value pending.
- `c_*`: the flow checks and the order of errors.
- `r_*`: a function that returns a reference.
- `p_*`: what the result holds once the cleanup changes the variable, and
  named results.
- `q_*`: `deinit` parameters and destructors.
- `e_*`: a cleanup that several ways share, and values of handlers.

## Status

The model follows rules 1 to 4 and 7 since #1460. It is behind on 13 probes
(`behind.json`):

- Rule 5: it keeps a value that only a handler, a cleanup or the code after
  the `try` reads for the whole protected body, also on ways that never get
  there (`e_*`, 6 probes, #1593). It keeps a variable that the cleanup
  assigns whole for the `try` too, though nothing reads it any more
  (`e_cleanup_assigns`, found by generated programs, #1866).
- Rule 5, the other way round: when every path of the body leaves by a
  `return` or a `break`, the model does not see that a call before it may
  still reach the handler, destroys the value too early, and then gets stuck
  when the handler reads it. A `try` with no `finally` shows the same. These
  two programs are `e_handler_value_used_return.mojo.held` and
  `e_handler_value_used_break.mojo.held`, held back since the elaborated
  program does not pass its own check
  ([held programs](../raising/README.md#probes), #1593).
- `r_test_after_finally.mojo.held` is held back for the same reason: the
  elaborated `try` may hold an `if 0` that releases nothing, which counts as
  a constant test, and with one of those the check rejects the test of an
  `Int` or a string anywhere in the program (#346). The program itself runs
  right (#1866).
- Rule 6, when the cleanup or a handler gives a field of the `deinit`
  parameter a new value or uses a field that another way does not
  (`q_deinit_*`, 4 probes, #1592).
- `v_cc_f_a` and `v_rp_f_a`: a field is copied where its last use before an
  assignment should move it. It is the same without a `finally` (#1594).

A program crashes the compiler, so it has no recorded result: the body of an
inner `try` always returns, its cleanup raises, and an outer `except` in the
same function catches the error
([record](../../../docs/conformance/compiler-bugs/issue-1460.json)).
