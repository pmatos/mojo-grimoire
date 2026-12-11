# D-0023 in detail: a `deinit self` moved out whole on one rejoining branch

This page holds the programs and the evidence for
[D-0023](decision-log.md#d-0023-a-deinit-self-moved-out-whole-on-one-rejoining-branch-is-destroyed-whole-on-the-other-provisional).
The decision log keeps only the summary, so that it stays within the
file-size budget.

## Summary

- Date: 2026-12-10
- Mojo release and commit: nightly 1.3.0.dev2026111905 (D-0007)
- Programs: two in `tests/conformance/structs/`,
  `deinit_method_moved_whole_on_one_branch` and
  `deinit_method_moved_whole_into_local_on_one_branch`, and a control
  ([detail](#programs)).
- Compiler: when one branch of an `if` moves a `deinit self` out whole and
  the branches rejoin, the path that keeps it destroys it whole after its
  last use and runs the struct's `__deinit__`; inside `__deinit__` the same
  shape recurses until the stack overflows ([detail](#compiler)).
- Model: destroys the fields one by one on the path that keeps the value,
  and never runs `__deinit__`.
- Classification: compiler bug, ruled by the human on 2026-12-10 (#915),
  provisional.
- Decision and rationale: the fixed compiler destroys the fields one by
  one on that path, as the pin does when the moving branch returns
  ([evidence](#evidence)). The model did so already.
- Upstream report: not filed; [the draft](compiler-bugs/d0023.json)
  awaits the human.

## Programs

`C` prints `drop` and its id when destroyed, and `W` holds two `C`, `a`
and `b`; its `__deinit__` prints `wdrop` and both ids, and a method
`other(deinit self)` prints `other` and `a`'s id. The pin and the model
disagree on these, and `tests/conformance/known.json` lists both under
D-0023:

| Program, in `tests/conformance/structs/` | Shape | Pin, both levels | Model, the fixed compiler |
|---|---|---|---|
| `deinit_method_moved_whole_on_one_branch` | `get(deinit self, c: Bool)`: `if c: self^.other()`, `else: print("no", self.b.id)`, then `print("tail")`; `main` calls `w^.get(False)` | `no 2`, `wdrop 1 2`, `drop 1`, `drop 2`, `tail`, `end` | `drop 1`, `no 2`, `drop 2`, `tail`, `end` |
| `deinit_method_moved_whole_into_local_on_one_branch` | `var t = self^` in place of `self^.other()`, then `print("moved", t.a.id)`; `main` calls `w^.get(False)` | `no 2`, `wdrop 1 2`, `drop 1`, `drop 2`, `tail`, `end` | `drop 1`, `no 2`, `drop 2`, `tail`, `end` |

A control on which the pin and the model agree,
`deinit_method_moved_whole_on_branch_taken_or_returning`, calls the
second program's `get(True)`, which takes the moving branch, then a
`get2(False)` whose moving branch ends in `return`, so the paths do not
rejoin: both print `moved 1`, `wdrop 1 2`, `drop 1`, `drop 2`, `tail`,
`--`, `drop 1`, `no 2`, `drop 2`, `tail`, `end`.

The reproducer, in [compiler-bugs/d0023.json](compiler-bugs/d0023.json),
is the same `if` inside `W.__deinit__`, `if self.a.id == 7: self^.other()`,
which no suite program holds: the pin's run of it does not end.

## Compiler

These runs were made on 2026-12-10 with the pinned nightly
1.3.0.dev2026111905, at the default level and at `-O0`; both levels print
the same for every program above.

- The reproducer prints `wdrop 1 2` and `no 2` over and over, about
  150,000 times each at the default level and about 30,000 at `-O0`, then
  crashes with a segmentation fault in a stack of `W::__deinit__` frames:
  on the path that keeps `self`, `self` is destroyed whole, which runs
  `W.__deinit__` again. The model prints `wdrop 1 2`, `drop 1`, `no 2`,
  `drop 2`, `tail`, `end`.
- Without the `if`, the same `__deinit__` prints `wdrop 1 2`, `drop 1`,
  `no 2`, `drop 2`, `tail`, `end` on the pin and in the model.

## Evidence

The fixed compiler destroys the fields of a `deinit self` one by one on
the path that keeps it, and never runs `__deinit__` there:
- a `deinit` parameter dies field by field, which is what `deinit` means
  and what the pin does everywhere else, the branch that returns included;
- the pin's choice depends only on whether the paths rejoin, which changes
  nothing on the path that keeps the value;
- in `__deinit__`, the pin's rule makes the destructor call itself without
  end, which cannot be intended.

So the human ruled on 2026-12-10 that this is a compiler bug (#915): the
model keeps destroying the fields one by one. The rejected alternative was
to follow the pin, destroying the whole value and running `__deinit__`,
recursively inside `__deinit__`. The ruling is provisional, until the
human has discussed it with Modular.

The draft report is stored in full in `upstream.draft_text` of
[compiler-bugs/d0023.json](compiler-bugs/d0023.json).
