# D-0012 in detail: an assignment whose value is the target itself destroys the old value first

This page holds the programs and the evidence of
[D-0012](decision-log.md#d-0012-an-assignment-whose-value-is-the-target-itself-destroys-the-old-value-first-provisional),
whose summary stays in the decision log, so that the log stays within the
file-size budget.

## Summary

The decision log held this summary of the entry until 2026-12-10,
when it came to keep one line for each entry and the fields moved here
(#853).

- Date: 2026-11-21
- Mojo release and commit: nightly 1.3.0.dev2026111905 (D-0007)
- Programs: eleven in `tests/conformance/structs/`, `assign_target_*`,
  listed [below](#programs).
- Compiler: in `o = o`, or `b = a and b` where `b` decides, it destroys
  the target's old value before it copies it, and reads the destroyed
  value; its default level and `-O0` print different values
  ([detail](#compiler)).
- Model: copies the value, then destroys the old one.
- Classification: compiler bug, for the whole family, the rows where the
  levels agree included; ruled by the human on 2026-11-21 (#248),
  provisional.
- Decision and rationale: the fixed compiler destroys the old value at
  its last use, as the pin does for any other target, at every level; a
  target that is an operand and decides is copied, then its old value is
  destroyed ([evidence](#evidence)). The model did
  so already.
- Upstream report: not filed; [the draft](compiler-bugs/d0012.json)
  awaits the human.

## Programs

The pin disagrees with the model on these eleven programs, which
`known.json` lists. `T` is `ImplicitlyCopyable`, with a printing
`__bool__` that returns `self.n != 0` and a printing `__deinit__`; in the
`assign_target_returned_ref*` programs it has no `__bool__`, prints
`init` when made and `del` when destroyed, and the table leaves out
their first lines, the `init` of each local. In the
`assign_target_optional_*` programs the variables are `Optional[T]`:

| Program, in `tests/conformance/structs/` | Statement | Pin, default level | Pin, `-O0` | Model, the fixed compiler |
| --- | --- | --- | --- | --- |
| `assign_target_self` | `o = o`, `o = T(4)` | del T 4, 1, del T 0 | del T 4, 4, del T 4 | del T 4, 4, del T 4 |
| `assign_target_and_right` | `b = a and b`, `a = T(1)`, `b = T(5)` | del T 5, bool 1, del T 1, 1, del T 1 | del T 5, bool 1, del T 1, 5, del T 5 | bool 1, del T 1, del T 5, 5, del T 5 |
| `assign_target_or_right` | `b = a or b`, `a = T(0)`, `b = T(5)` | del T 5, bool 0, del T 0, 0, del T 0 | del T 5, bool 0, del T 0, 5, del T 5 | bool 0, del T 0, del T 5, 5, del T 5 |
| `assign_target_and_left` | `a = a and b`, `a = T(0)`, `b = T(5)` | bool 0, del T 0, del T 5, 5, del T 5 | bool 0, del T 0, del T 5, 0, del T 0 | bool 0, del T 5, del T 0, 0, del T 0 |
| `assign_target_or_right_unread` | `b = a or b`, `a = T(1)`, `b = T(5)` | del T 5, bool 1, del T 1, 1, del T 1 | the same | bool 1, del T 5, del T 1, 1, del T 1 |
| `assign_target_field` | `h.u = h.t and h.u`, `h = H(T(0), T(7))` | del T 7, bool 0, 0, del T 0, del T 0 | the same | bool 0, del T 7, 0, del T 0, del T 0 |
| `assign_target_returned_ref` | `a = pick(a, b, True)`, `a = T(1)`, `b = T(5)` | pick 1 5, del 1, del 5, a 0, del 0 | pick 1 5, del 1, del 5, a 1, del 1 | pick 1 5, del 1, del 5, a 1, del 1 |
| `assign_target_returned_ref_right` | `b = pick(a, b, False)`, `a = T(1)`, `b = T(5)` | pick 1 5, del 5, del 1, b 0, del 0 | pick 1 5, del 5, del 1, b 5, del 5 | pick 1 5, del 5, del 1, b 5, del 5 |
| `assign_target_returned_ref_single` | `a = same(a)`, `a = T(1)` | same 1, del 1, a 0, del 0 | same 1, del 1, a 1, del 1 | same 1, del 1, a 1, del 1 |
| `assign_target_optional_and` | `b = a and b`, `a = T(1)`, `b = T(5)` | del T 5, del T 1, 1, del T 1 | del T 5, del T 1, 5, del T 5 | del T 1, del T 5, 5, del T 5 |
| `assign_target_optional_or` | `b = a or b`, `a = None`, `b = T(5)` | del T 5, then `b.value()` aborts | del T 5, 5, del T 5 | del T 5, 5, del T 5 |

Each prints the target's `n` after the assignment. In `assign_target_self`,
`assign_target_and_right`, `assign_target_or_right` and
`assign_target_and_left`, the pin reads the target after it destroyed
it, and its two levels print different values. In `assign_target_or_right_unread` and
`assign_target_field`, the levels agree, but the pin still destroys the
old value before the test, before it is known whether the target is the
result. The `assign_target_returned_ref*` programs (#879) reach the
target through a returned reference: `pick(ref a: T, ref b: T, f: Bool)
-> ref [a, b] T` returns `a` when `f` is true and `b` otherwise, and
`same(ref a: T) -> ref [a] T` returns `a`. The pin destroys the old target
at the store, before it copies the value through the reference, so it
reads a destroyed value; the order of the destructions is the same at
both levels, and the model keeps it ([evidence](#evidence)).

## Compiler

For an assignment to another variable, such as `p = o` with `p = T(8)`,
`o = T(4)` and `o` not used later, the pin destroys the old `p`, copies
`o` into `p`, and destroys `o`, whose last use the copy is: it prints
`del T 8`, `del T 4`, `4`, at every level. Through a call that returns a value,
`b = pick(a, b)`, it calls `pick` and copies its result before it
destroys the old `b`: `pick`, `del T 5`, `del T 1`, `5`. A call that
returns a reference to the target shows the bug instead
(`assign_target_returned_ref*`).

When the value is the target itself, the pin applies the first order to
one value: it destroys the old value and then copies it, so it reads a
destroyed value. With `-O0` the destroyed bytes are still there and the
program prints the old value; the default build prints what the optimizer
left. Mojo 1.2.0 prints what the pin's default level prints for `o = o`,
`b = a and b` and `a = a and b`, and the nightlies 1.3.0.dev2026111705,
1.3.0.dev2026112017 and 1.3.0.dev2026112105 print what the pin prints, at
both levels.

A struct with its own copy constructor is moved at its last use instead of
copied, so `o = o` then prints `4` and destroys nothing early. That is the
move, not a rule for self-assignment.

An `Optional[T]` or a tuple that holds a `T` shows the bug too (#1332,
2026-12-22), and there the default level can end the program. With
`o: Optional[T] = T(4)`, `o = o` prints `del T 4` and then the program
crashes when it reads the value; with an empty `a` and `b` holding `T(5)`,
`b = a or b` leaves a `b` that is empty, so `b.value()` aborts; and after
`t = t`, a tuple prints numbers that change from run to run. `-O0` prints
the old values, and so does the model. The two programs with `and` and `or`
are in the suite. `o = o` and `t = t` are only in the draft, since what the
default level prints for them, a memory address in the report of the crash
or the destroyed numbers, changes from run to run, so it can't be recorded.

## Model

The model copies the value and then destroys the old one. As the pin
does for any other target, the old value dies at its last use: for a
fresh target that comes before the expression, and when the target is an
operand, it comes inside the expression, at the copy when the target
decides, so the old value dies after it. Main already did so for
`o = o`, and part 2 of #191 does it for `and` and `or`. In `assign_target_and_left`, the model
destroys `b`, whose last use is the right-hand side, before the replaced
`a`, as the pin does for `a = first(a, b)` (#252).

## Evidence

- Every other target's old value dies at its last use, at every level,
  on the pin, on Mojo 1.2.0 and on the nightly 1.3.0.dev2026112017 (the
  probes on #248). A fresh target's dies before the expression: `p = o`
  prints `del T 8` before it copies `o`. Through a call that returns a
  value, the old `b` of `b = pick(a, b)` dies after the call, its last use.
- The default level and `-O0` print different values for the same
  program, which no fixed compiler would do.
- The twin `c = a and b`, whose target `c` is not an operand, prints
  `del T 9`, `bool 1`, `del T 1`, `del T 5`, `5`, `del T 5` at both
  levels, and the model agrees.
- `h.u = h.u` prints `del T 7`, `7`, `del T 1`, `del T 7` at both levels,
  and the model agrees, so it needs no record.
- Through a returned reference, the twins whose reference does not
  point into the target when it runs print the same at both levels, and
  the model agrees (#879, 2026-12-11): `b = pick(a, b, True)` prints
  `pick 1 5`, `del 5`, `del 1`, `b 1`, and `a = pick(a, b, False)` prints
  `pick 1 5`, `del 1`, `del 5`, `a 5`: the old target dies at the store,
  then the other value the reference may point into. A fresh target,
  `c = pick(a, b, True)` with `c = T(9)`, dies before the call: `del 9`,
  `pick 1 5`, `del 5`, `del 1`, `c 1`. Where each value dies is fixed
  before the program runs, so `a = pick(a, b, True)` keeps the order of
  `a = pick(a, b, False)`, and the fixed compiler differs from the pin
  only in copying before the store.
