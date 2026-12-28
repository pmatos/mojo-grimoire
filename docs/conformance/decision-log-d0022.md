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
- Widened on 2026-12-28 (#2460) to a field that an assignment after the
  loop replaces, with six more programs there, `replaced_field_*`
  ([detail](#a-field-given-a-new-value-after-the-loop)).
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

The human widened this entry on 2026-12-28 to a second shape, which the
weekly bug hunt found by rewriting probes at random (#2460). A field of a
local dies on its own too when a later assignment replaces it, and the pin,
1.4.0.dev2026121305, destroys it before the loop in the same way, in a
function with no `deinit self`. The limits are those above, so the cause is
taken to be the same.

`W` holds two fields `a` and `b` of a struct `C` that prints `drop` and its
`id` when destroyed. `main` makes `w = W(C(1), C(2))`, runs a `for` loop of
two that prints `"loop", w.a.id`, then `w.a = C(3)` and
`print("end", w.a.id)`. Both levels print the same in every row, and
`tests/conformance/known.json` lists each program under D-0022:

| Program, in `tests/conformance/structs/` | Change | Pin, both levels | Model, the fixed compiler |
|---|---|---|---|
| `replaced_field_read_in_loop` | none | `drop 1`, `loop 1`, `loop 1`, `end 3`, `drop 3`, `drop 2` | `loop 1`, `loop 1`, `drop 1`, `end 3`, `drop 3`, `drop 2` |
| `replaced_field_read_in_loop_test` | a `while` loop whose test reads `w.a.id + 1`, its body prints `loop i` | `drop 1`, `loop 0`, `loop 1`, `end 3`, `drop 3`, `drop 2` | `loop 0`, `loop 1`, `drop 1`, `end 3`, `drop 3`, `drop 2` |
| `replaced_field_read_before_and_in_loop` | `print("before", w.a.id)` before the loop | `drop 1`, `before 1`, `loop 1`, `loop 1`, `end 3`, `drop 3`, `drop 2` | `before 1`, `loop 1`, `loop 1`, `drop 1`, `end 3`, `drop 3`, `drop 2` |
| `replaced_field_changed_in_loop` | `w.a.id += 10` first in the loop | `drop 1`, `loop 11`, `loop 21`, `end 3`, `drop 3`, `drop 2` | `loop 11`, `loop 21`, `drop 21`, `end 3`, `drop 3`, `drop 2` |
| `replaced_field_string_read_in_loop` | the loop reads a `String` of the field | rejected: "field 's.user.name' destroyed out of the middle of a value, preventing the overall value from being destroyed" | accepted; destroys the field after the loop |
| `replaced_field_list_read_in_loop` | the loop reads elements of a `List` of the field | rejected: "field 't.row.cells._storage._alloc' destroyed out of the middle of a value, preventing the overall value from being destroyed" | accepted; destroys the field after the loop |

Three controls beside them, on which the pin and the model agree, hold
shapes where the pin destroys the field at its last use:
`replaced_field_read_straight` (no loop), `replaced_field_read_after_loop`
(a read between the loop and the assignment) and
`replaced_field_whole_in_loop` (`show(w.a)` in the loop).

Outside the suite, the pin destroys the field early in a loop in a loop too,
and when the loop reads the other field as well, which survives. It rejects
a program whose loop reads an `ArcPointer` of the field. It agrees with the
model with an `if` in place of the loop, with a `while True` that ends in
`break`, when the field is replaced in the loop or on one path only, and when
the whole value is replaced.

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
On 2026-12-28 the human ruled that a field replaced after the loop is the same
bug; the rejected alternative was a record of its own.

The draft report is stored in full in `upstream.draft_text` of
[compiler-bugs/d0022.json](compiler-bugs/d0022.json).
