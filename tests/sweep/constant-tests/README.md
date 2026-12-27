# Feature: code beside a constant test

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
4. **An operand that a literal rules out is not instantiated.** In `True or b`
   and `False and b` the names, the types and the raised errors of `b` are checked
   (`ha_7`, `ha_8`, `ia_28`). Everything that only the instantiation of a function
   finds is not: a list literal of the wrong length or a float where an `Int` is
   expected, a constant index past the end, and the same in the functions that
   `b` calls (`ha_*`, `ia_*`). A branch and a loop that a literal rules out follow the
   same rule. The literal can be a number (`1 or b`, `0.0 and b`), a sum or
   a comparison of literals, `not` one of these, or `Bool()`. A text, `None` and
   the call `Bool(True)` are none (`ic_*`, `ie_*`).
5. **The same literals decide which paths exist.** In `True or b` a value that `b` reads need
   not be initialized (`ia_20`), and in `Bool(True) or b` and `(True or False) or b` it must be
   (`ie_4`, `ie_9`).

The names `r1`, `r2` and so on are random functions of nested
`if`, `while True` and `while False` with such tests, and values that print when
they die.

6. **A converted integer literal is one too.** `Int8(1)`, `Int(1)` and `Float32(1)` count, and
   so do sums and comparisons of them, computed in their type (`if_*`, `ig_*`): `ig_6` adds
   `Int8(-128)` twice and gets zero. A converted float literal, `Int.MAX` and `Bool(1)`
   do not count.

Where a variable, a text, or an `and` or `or` of literals decides, as in `n > 5 and False and b`
and `(True or False) or b`, `-O0` instantiates `b` and
rejects what `-O3` accepts. That is the compiler bug D-0014, so the folder holds no
probe of it, and the model rejects these programs.

## Status

The model agrees with every probe but some of point 6, which `behind.json` lists: it takes a
converted literal as a constant where a statement decides which paths exist, but only plain
ones as an operand of `and` or `or` and where the branch that is left out has a type error.
