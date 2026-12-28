# D-0022 in detail: a dying field destroyed before a loop that reads it

This page holds the programs and the evidence for
[D-0022](decision-log.md#d-0022-a-dying-field-is-destroyed-before-a-loop-that-reads-it-provisional).
The decision log keeps only the summary, so that it stays within the
file-size budget.

## Summary

- Date: 2026-12-10
- Mojo release and commit: nightly 1.3.0.dev2026111905 (D-0007)
- Programs: five in `tests/conformance/structs/`, the four
  `deinit_field_*read_in_loop*` and `deinit_method_field_read_in_loop`
  ([detail](#programs)).
- Compiler: when a value dies field by field and a field's last uses are
  reads of its sub-fields inside a `while` loop, it destroys the field
  before the loop, which then reads it; with a `List` sub-field it
  rejects the program instead ([detail](#compiler)).
- Model: destroys the field after the loop, at its last use.
- Classification: compiler bug, ruled by the human on 2026-12-10 (#898),
  provisional.
- Decision and rationale: the fixed compiler destroys the field at its
  last use, as the pin does without the loop, with a read after it, and
  for a local read the same way ([evidence](#evidence)). The model did so
  already.
- Upstream report: not filed; [the draft](compiler-bugs/d0022.json)
  awaits the human.

## Programs

`C` is `ImplicitlyCopyable`, with an `id` and a printing `__deinit__`.
`W` holds two `C` fields, `a` and `b`, and its `__deinit__` (or, in the
last program, a method `consume(deinit self)`) runs
`while i < 2: print("loop", self.a.id, i)`, then `print("after", self.b.id)`.
`main` builds `W(C(1), C(2))` and prints `end`. The pin and the model
disagree on these, and `tests/conformance/known.json` lists each under
D-0022:

| Program, in `tests/conformance/structs/` | Change | Pin, both levels | Model, the fixed compiler |
|---|---|---|---|
| `deinit_field_read_in_loop` | none, the program of #898 | `drop 1`, `loop 1 0`, `loop 1 1`, `after 2`, `drop 2`, `end` | `loop 1 0`, `loop 1 1`, `drop 1`, `after 2`, `drop 2`, `end` |
| `deinit_field_inner_read_in_loop` | `C` holds `inner: D`, `D` prints `dropD`, the loop reads `self.a.inner.id` | `dropD 10`, `drop 1`, `loop 10 0`, `loop 10 1`, `after 2`, `dropD 20`, `drop 2`, `end` | `loop 10 0`, `loop 10 1`, `dropD 10`, `drop 1`, `after 2`, `dropD 20`, `drop 2`, `end` |
| `deinit_field_read_in_loop_test` | the loop's test reads `self.a.id + 1`, its body prints `loop i` | `drop 1`, `loop 0`, `loop 1`, `after 2`, `drop 2`, `end` | `loop 0`, `loop 1`, `drop 1`, `after 2`, `drop 2`, `end` |
| `deinit_field_list_read_in_loop` | `C` holds `s: List[Int]`, the loop reads `len(self.a.s)` and `self.a.s[0]` | rejected: "field 'self.a.s._storage._alloc' destroyed out of the middle of a value, preventing the overall value from being destroyed" | `loop 3 1 0`, `loop 3 1 1`, `drop 1`, `after 2`, `drop 2`, `end` |
| `deinit_method_field_read_in_loop` | the loop is in `consume(deinit self)`, called as `w^.consume()` | `drop 1`, `loop 1 0`, `loop 1 1`, `after 2`, `drop 2`, `end` | `loop 1 0`, `loop 1 1`, `drop 1`, `after 2`, `drop 2`, `end` |

Four controls in the same directory, on which the pin and the model
agree, hold the shapes where the pin destroys the field at its last use:
`deinit_field_read_straight` (no loop), `deinit_field_read_after_loop`
(a read after the loop), `deinit_field_whole_in_loop` (`show(self.a)` in
the loop) and `local_field_read_in_loop` (a local `var a = C(1)` read
through `a.id` in a loop).

## Compiler

These runs were made on 2026-12-10 with the pinned nightly
1.3.0.dev2026111905, with `mojo build` at the default level and at `-O0`;
both levels agree on every program. The pin destroys the field before
the loop when the field's last uses are reads of its sub-fields inside a
`while` loop, in its body or its test, and the value dies field by field:
`self` in `__deinit__`, or a `deinit self` parameter of another method.
It destroys the field at its last use when there is no loop, when an `if`
stands in place of the loop, when the field is read after the loop, when
the loop passes the field whole, and for
a local read through a sub-field in a loop. When the loop reads `self.b`
too, `self.b` survives the loop, but `self.a` still dies before it.

## A field given a new value after the loop

Found on 2026-12-27 by rewriting probes at random. A field of a local dies
on its own too when a later assignment replaces it, and the pin,
1.4.0.dev2026121305, destroys it before the loop in the same way, in a
function with no `deinit self`. The limits are those above, so the cause is
taken to be the same. The ruling names only the first shape: whether it
covers this one awaits the human, and no suite program holds it yet.

`P` holds `w` and `v` of a `Movable` struct `W` that prints `del` and its
`n` when destroyed. `main` makes `p = P(W(1, 1), W(2, 2))`, runs a `for` loop
of two that prints `p.w.n`, then `p.w = W(3, 3)` and `print("end", p.w.n)`.

| Variant | Pin prints | Model prints |
|---|---|---|
| none | `del 1`, `1`, `1`, `end 3`, `del 3`, `del 2` | `1`, `1`, `del 1`, `end 3`, `del 3`, `del 2` |
| a `while` loop whose test reads `p.w.n + 1`, printing `it i` | `del 1`, `it 0`, `it 1`, `end 3`, `del 3`, `del 2` | `it 0`, `it 1`, `del 1`, `end 3`, `del 3`, `del 2` |
| the loop prints `p.v.n` too | `del 1`, `1 2`, `1 2`, `end 3`, `del 3`, `del 2` | `1 2`, `1 2`, `del 1`, `end 3`, `del 3`, `del 2` |
| `print("before", p.w.n)` before the loop | `del 1`, `before 1`, `1`, `1`, `end 3`, `del 3`, `del 2` | `before 1`, `1`, `1`, `del 1`, `end 3`, `del 3`, `del 2` |
| `p.w.n += 1` first in the loop | `del 1`, `2`, `3`, `end 3`, `del 3`, `del 2` | `2`, `3`, `del 3`, `end 3`, `del 3`, `del 2` |

A loop in a loop does the same. The pin agrees with the model when the loop
passes `p.w` whole, when `p.w.n` is read between the loop and the assignment,
with an `if` in place of the loop, with a `while True` that ends in `break`,
when `p.w` is replaced in the loop or on one path only, and when `p` is
replaced whole.

When the loop reads a `String`, a `List` or an `ArcPointer` of the field, the
pin rejects the program instead, "field 's.user.name' destroyed out of the
middle of a value, preventing the overall value from being destroyed", as
for the first shape. The same program builds without the loop.

## Evidence

The fixed compiler destroys the field after the loop, at its last use:
- the loop reads a value whose destructor has already run, which cannot
  be intended, and with a `List` sub-field the pin rejects a program whose
  field is used only after the destruction;
- the pin destroys the field at its last use in every neighbouring shape
  above, which is the rule for a value that dies field by field
  ([semantics-elaboration.md](../decisions/semantics-elaboration.md)).

So the human ruled on 2026-12-10 that this is a compiler bug (#898): the
model keeps destroying the field after its last use. The rejected
alternative was to follow the pin and destroy the field before the loop.
The ruling is provisional, until the human has discussed it with Modular.

The draft report is stored in full in `upstream.draft_text` of
[compiler-bugs/d0022.json](compiler-bugs/d0022.json).
