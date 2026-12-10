# D-0018 in detail: a loop whose last use of a variable stores into a field

This page holds the programs and the evidence for
[D-0018](decision-log.md#d-0018-a-loop-whose-last-use-of-a-variable-stores-into-a-field-destroys-it-each-iteration-provisional).
The decision log keeps only the summary, so that it stays within the
file-size budget.

## Programs

Two suite programs hold the shape, and `tests/conformance/known.json`
lists both under D-0018:

- `tests/conformance/ownership/assign_field_loop_unused_after.mojo`, the
  program of #776: a `var` parameter `w: W` with two fields `a` and `b`,
  and a `while` loop whose body stores `C(10 + i)` into `w.a` and prints
  `w.a.id`, two iterations, then `print("end")`.
- `tests/conformance/ownership/assign_field_loop_return.mojo`, from a
  comment on #776: a local `w`, a loop whose body stores into `w.a`, then
  returns from the function in its second iteration.

[compiler-bugs/d0018.json](compiler-bugs/d0018.json) holds the first in
full, as the reproducer.

## Compiler

These runs were made on 2026-12-10 with the pinned nightly
1.3.0.dev2026111905, each program built with `mojo build` with no flag,
the default, and with `-O0`. The two levels print the same in every row.

| Program | Pin prints | Model prints |
|---|---|---|
| `assign_field_loop_unused_after` | `drop 1`, `it 10`, `drop 10`, `drop 2`, `drop 10`, `it 11`, `drop 11`, `drop 2`, `drop 11`, `drop 2`, `end` | `drop 1`, `it 10`, `drop 10`, `it 11`, `drop 11`, `drop 2`, `end` |
| `assign_field_loop_return` | `drop 1`, `drop 10`, `drop 2`, `drop 10`, `drop 11`, `drop 2` | `drop 1`, `drop 10`, `drop 11`, `drop 2` |

So when the body's only uses of `w` are stores into a field, with or
without reads of that field, and `w` is not used after the loop, the pin
destroys `w` whole, both fields, at the end of each iteration. It then
treats `w` as alive again: the next iteration's store destroys the old
`w.a` a second time, and `w.b`, which the loop never touches, is
destroyed once per iteration and again where the loop is left. The same
holds with no read in the body, with `break`, with `continue`, in a
nested loop, with a store into each field, with a store into `w.b` only,
for a local `w` and for a `var` parameter.

## Evidence

The fixed compiler destroys each value once: an old `w.a` at the store
that replaces it, and the rest of `w` where the loop is left, by its test,
a `break` or a `return`. The pin itself does so in the close variants, at
both levels:

| Variant | Pin prints, correctly |
|---|---|
| a read of `w.a` after the loop, three iterations | `drop 1`, `drop 10`, `drop 11`, `end 12`, `drop 12`, `drop 2` |
| a read of `w.b` after the loop | `drop 1`, `drop 10`, `drop 11`, `end 2`, `drop 12`, `drop 2` |
| `assign_field_loop_return` with a read of `w.a` after the loop, which the `return` skips | `drop 1`, `drop 10`, `drop 11`, `drop 2` |
| a read of `w.a` before the store, `ownership/assign_field_loop` in the suite | `it 1`, `drop 1`, `it 10`, `drop 10`, `it 11`, `drop 11`, `drop 12`, `drop 2`, `end` |
| `w` assigned whole in the loop | `drop 1`, `drop 2`, `drop 10`, `drop 20`, `drop 11`, `drop 21`, `end` |
| `w` a `mut` parameter, read by the caller after the call | `drop 1`, `drop 10`, `drop 11`, `end g`, `after g 12`, `drop 12`, `drop 2` |

The third row takes the same path as `assign_field_loop_return` and
prints what the model prints for it: a read after the loop that never runs
changes what the pin destroys. Modular accepted the bug as
modular/modular#7759, whose expected behaviour is each value destroyed
once, after its last use, and the fix approved in modular/modular#7801
destroys the variable once, on the loop exit path.

So the human ruled on 2026-12-10 that this is a compiler bug (#776): the
model keeps destroying each value once, as the pin does in the close
variants. The rejected alternative was to follow the pin's repeated
destruction. The ruling is provisional, until the human has discussed it
with Modular. It is a bug apart from D-0015, where the body assigns the
whole variable and only the loop test reads it, a shape that
modular/modular#7759 and modular/modular#7801 leave out.

The comment for modular/modular#7759, with the cases it lacks, is stored
in full in `upstream.draft_text` of
[compiler-bugs/d0018.json](compiler-bugs/d0018.json), for the human.
