# Feature: complex numbers, forms

More probes of complex numbers (#2507). The rule is in
[complex](../complex/README.md); this folder holds the probes of the round that
tried to break it, each written with the result that the rule predicted.

- `making`: what an initializer takes, and what tells the type when the brackets
  leave something out
- `operators`: `{…}` and `[…]` beside an operator, misfits, and methods called by
  name
- `values`: numbers of bools, infinities and NaN, and printing
- `programs`: functions with parameters, containers, types of the program, and
  small programs
- `compile_time`: constants, parameters and the limits of a square root
- `errors`: which of two errors comes first
- `names`: imports
- `random`: 25 generated programs over fourteen types of parts, with 1, 2 and 4
  lanes, whose 270 lines were predicted in exact arithmetic. `random_4` holds the
  two of 270 generated programs that put complex numbers into functions, structs,
  containers and constants on which the model was wrong at first

The model gives `r_k_norm_same`, a likely compiler bug
(`docs/conformance/compiler-bugs/issue-2507-constant-lanes.json`), the result of a run (#2501).
