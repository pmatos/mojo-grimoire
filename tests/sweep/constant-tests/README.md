# Feature: other tests beside a constant test

Part of #346 ([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
A constant test is one whose value the compiler knows from literals alone, such
as `True`, `not 0` or `1 < 2`.

## Rule

This rule explains the recorded result of every probe in this folder.

1. **Independence.** A test of a number, a `String`, a list, a dictionary, an
   `Optional` or a view gives what its `__bool__` gives, whatever constant test
   stands in the same program: around it (`w_*`), before it (`i_*`, `f_*`,
   `z_*`), in one condition with it (`o_*`), or in another function (`h_other`).
2. **Dead code is no use.** A value named only in code that a constant test
   rules out dies after its last use elsewhere: in a branch (`d_dead_branch`,
   `d_true_else`), in a skipped operand (`d_skipped`) and in the body of a
   loop that never runs (`d_never_loop_*`).
3. **An endless loop ends at its `break`.** What only the code after it needs
   lives until then (`d_loop_after`), and what only its body needs dies at the
   `break` (`d_loop_break`).

The names `r1`, `r2` and so on are random functions of nested
`if`, `while True` and `while False` with such tests, and values that print when
they die.

## Status

The model agrees on all but two. It takes the body of `while False:` for a use,
so the value dies at that loop (`d_never_loop_read`, `d_never_loop_unread`).
