# D-0021 in detail: a field moved out before nested loops that only the inner loop refills

This page holds the programs and the evidence for
[D-0021](decision-log.md#d-0021-a-field-moved-out-before-nested-loops-that-only-the-inner-loop-refills-is-rejected-provisional).
The decision log keeps only the summary, so that it stays within the
file-size budget.

## Summary

- Date: 2026-12-10;
  resolved 2026-12-14 at the move to the nightly 1.4.0.dev2026121305 (#1392)
- Mojo release and commit: nightly 1.3.0.dev2026111905 (D-0007)
- Programs: four in `tests/conformance/ownership/`,
  `assign_field_moved_before_nested_loops*` ([detail](#programs)).
- Compiler: rejects the move, "value 'w.a' cannot be consumed, because 'w'
  is used later", when only the inner of two nested loops stores the field
  again before the field is stored after the loops
  ([detail](#compiler)).
- Model: accepts and runs the program, destroying each value once.
- Classification: compiler bug, ruled by the human on 2026-12-10 (#861),
  provisional.
- Decision and rationale: the fixed compiler accepts these programs, as
  the pin accepts the same program with one loop, with the inner loop
  under an `if`, and with a whole local in place of the field
  ([evidence](#evidence)). The model did so already.
- Upstream report: none needed, since the nightly 1.4.0.dev2026121305
  fixes it ([detail](#resolved-at-the-move-to-140dev2026121305)).

## Programs

`C` is `ImplicitlyCopyable` with a printing `__deinit__`, `W` holds two
`C` fields `a` and `b`, and `take(var c: C) -> C` prints `took` and
returns `C(c.id + 1)`. Each program starts
`var w = W(C(1), C(2))`, `var t = take(w.a^)`, and ends
`w.a = C(699)` after the loops. The pin rejects each at the move, at the
default level and with `-O0`, and `tests/conformance/known.json` lists
each under D-0021:

| Program, in `tests/conformance/ownership/` | Loops | After the loops | Model, the fixed compiler |
|---|---|---|---|
| `assign_field_moved_before_nested_loops` | `while i < 2:`, then `while j < 2: w.a = C(620 + j)` | `print("after", w.a.id, t.id)` | `took 1`, `drop 1`, `drop 620`, `drop 621`, `drop 620`, `drop 621`, `after 699 2`, `drop 2`, `drop 699`, `drop 2` |
| `assign_field_moved_before_nested_loops_print` | the same, with `print("set", w.a.id)` after the store | the same | the same, with `set 620` and `set 621` before each drop |
| `assign_field_moved_before_nested_loops_three` | three nested loops, the innermost storing `w.a` | the same | as the first |
| `assign_field_moved_before_nested_loops_unread` | as the first | `print("after", t.id)` | `took 1`, `drop 1`, `drop 620`, `drop 621`, `drop 620`, `drop 621`, `drop 699`, `drop 2`, `after 2`, `drop 2` |

Three controls in the same directory, which the pin accepts and the model
agrees with, hold the neighbouring shapes:
`assign_field_moved_before_loop_in_if` (the inner loop alone, under
`if t.id > 0:`), `assign_field_moved_before_if_in_loop` (an `if` in the
loop stores the field) and `assign_local_moved_before_nested_loops` (the
nested loops on a whole local `x`). The one-loop shape is
`assign_field_loop_moved_before`, recorded by #849.

## Compiler

These runs were made on 2026-12-10 with the pinned nightly
1.3.0.dev2026111905, with `mojo build` at the default level and at `-O0`;
both levels agree on every program:

- the four programs above: "value 'w.a' cannot be consumed, because 'w'
  is used later" at `take(w.a^)`, then "failed to run the pass manager";
- one loop, the inner loop under an `if`, an `if` in the loop, and the
  nested loops on a whole local: accepted, and each value is destroyed
  once, as the model prints;
- the outer loop also storing `w.a`: the build does not finish, a hang
  recorded with #846's in
  [compiler-bugs/issue-846.json](compiler-bugs/issue-846.json);
  1.4.0.dev2026121305 builds it, and each value is destroyed once.

## Evidence

The fixed compiler accepts these programs:
- in each, the field is stored again before any read of it or of `w`, so
  nothing reads the moved-out field;
- the pin accepts the same programs with one loop, with the inner loop
  under an `if` and with an `if` in the loop, so its rule for a field
  stored again in a loop is to accept;
- it accepts the same nested loops on a whole local, so the nesting alone
  is no reason to reject.

So the human ruled on 2026-12-10 that this is a compiler bug (#861): the
model keeps accepting and running these programs, destroying each value
once. The rejected alternative was to change the model's join of the
loop states to reject the nested-loop shapes as `partiallyDestroyed`. The
ruling is provisional, until the human has discussed it with Modular.

modular/modular#7787, open and labelled accepted, reports the same
rejection with nested loops that do not store the field, and its triage
names the lifetime checker's fixed point over the outer loop as the
cause. The draft is a comment on it with the shape it lacks, a store in
the inner loop; the human decides whether to post it, as for D-0018. It
is stored in full in `upstream.draft_text` of
[compiler-bugs/d0021.json](compiler-bugs/d0021.json).

## Resolved at the move to 1.4.0.dev2026121305

The nightly 1.4.0.dev2026121305 accepts the four programs and runs them
as the model does, destroying each value once, and `known.json` no longer
lists them (#1392).

## Upstream report

None needed, since the nightly 1.4.0.dev2026121305 fixes it, and with it
the shape of modular/modular#7787, filed by others. The draft comment
stays in [its record](compiler-bugs/d0021.json), unposted.
