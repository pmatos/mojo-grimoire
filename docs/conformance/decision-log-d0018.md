# D-0018 in detail: a loop whose last use of a variable stores into a field

This page holds the programs and the evidence for
[D-0018](decision-log.md#d-0018-a-loop-whose-last-use-of-a-variable-stores-into-a-field-destroys-it-each-iteration-provisional).
The decision log keeps only the summary, so that it stays within the
file-size budget.

## Summary

The decision log held this summary of the entry until 2026-12-10,
when it came to keep one line for each entry and the fields moved here
(#853).

- Date: 2026-12-10
- Mojo release and commit: nightly 1.3.0.dev2026111905 (D-0007)
- Programs: four in `tests/conformance/ownership/`
  ([detail](#programs)).
- Widened on 2026-12-10 (#928) to a field stored in the loop and stored
  again after it, before any read ([detail](#a-field-stored-again-after-the-loop)).
- Compiler: when the body uses `w` only through `w.a`, assigned before
  any read, and `w` is unused after the loop, `w` is destroyed whole after
  each iteration and its old `w.a` again ([detail](#compiler)).
- Model: destroys each value once.
- Classification: compiler bug, ruled by the human on 2026-12-10 (#776),
  provisional.
- Decision and rationale: the fixed compiler destroys each value once, as
  the pin does when `w` is read after the loop before any store into the
  field ([evidence](#evidence)). The model did so already.
- Upstream report: modular/modular#7759, filed by others;
  [a comment](compiler-bugs/d0018.json) for it awaits the human.

## Programs

Four suite programs hold the shape, and `tests/conformance/known.json`
lists them under D-0018: the two below, and the two of
[a field stored again after the loop](#a-field-stored-again-after-the-loop).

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

So when the body uses `w` only through fields that it assigns before any
read, `w.a` here, and `w` is not used after the loop, the pin destroys `w` whole,
both fields, at the end of each iteration. It then treats `w` as alive
again: the next iteration destroys the old `w.a` a second time, before its
store, and `w.b`, which the loop never touches, is destroyed once per
iteration and again where the loop is left. With `print("top")` first in
the body of the first program, the pin prints `drop 1`, `top`, `it 10`,
`drop 10`, `drop 2`, `drop 10`, `top`, and so on: the second `drop 10`
comes before the next `top`.

The same holds in these variants of a local `w = W(C(1), C(2))`, all
outside the suite, each with `f(3)` in `main` and `print("done")` after
the call. Each `while i < n` loop increments `i` and stores
`w.a = C(10 + i)`, unless the row says otherwise:

| Variant | Pin prints | Each value once |
|---|---|---|
| nothing else, `print("end")` after the loop | `drop 1`, `drop 10`, `drop 2`, `drop 10`, `drop 11`, `drop 2`, `drop 11`, `drop 12`, `drop 2`, `drop 12`, `drop 2`, `end`, `done` | `drop 1`, `drop 10`, `drop 11`, `drop 12`, `drop 2`, `end`, `done` |
| `if i == 1: break` after the store | `drop 1`, `drop 10`, `drop 2`, `drop 10`, `drop 11`, `drop 2`, `end`, `done` | `drop 1`, `drop 10`, `drop 11`, `drop 2`, `end`, `done` |
| `i += 1` first, `if i == 2: continue` before the store | `drop 1`, `drop 11`, `drop 2`, `drop 11`, `drop 2`, `drop 11`, `drop 13`, `drop 2`, `drop 13`, `drop 2`, `end`, `done` | `drop 1`, `drop 11`, `drop 13`, `drop 2`, `end`, `done` |
| a nested loop of two, `w.a = C(10 * (i + 1) + j)`, both loops of two | `drop 1`, `drop 10`, `drop 2`, `drop 10`, `drop 11`, `drop 2`, `drop 11`, `drop 2`, `drop 11`, `drop 20`, `drop 2`, `drop 20`, `drop 21`, `drop 2`, `drop 21`, `drop 2`, `drop 21`, `drop 2`, `end`, `done` | `drop 1`, `drop 10`, `drop 11`, `drop 20`, `drop 21`, `drop 2`, `end`, `done` |
| `w.b = C(20 + i)` too, two iterations | `drop 1`, `drop 2`, `drop 10`, `drop 20`, `drop 10`, `drop 20`, `drop 11`, `drop 21`, `drop 11`, `drop 21`, `end`, `done` | `drop 1`, `drop 2`, `drop 10`, `drop 20`, `drop 11`, `drop 21`, `end`, `done` |
| `w.b = C(20 + i)` only | `drop 2`, `drop 1`, `drop 20`, `drop 20`, `drop 1`, `drop 21`, `drop 21`, `drop 1`, `drop 22`, `drop 1`, `drop 22`, `end`, `done` | `drop 2`, `drop 20`, `drop 21`, `drop 1`, `drop 22`, `end`, `done` |

The model prints the last column in the first and the last three rows. It
reads no `break` or `continue` yet, so it cannot run the second and third.
The pin also destroys values repeatedly for a `var` parameter `w`. It
destroys each value once when the loop runs no iteration, printing
`drop 1`, `drop 2`, `end`, `done`.

## A field stored again after the loop

The human widened this entry on 2026-12-10 (#928) to a second shape: `w`
is read after the loop, but the loop's last use of `w.a` is a store, and
`w.a` is stored again after the loop before any read. A local
`w = W(C(1), C(2))`, a `while` loop whose body prints `"in", w.a.id` and
then stores into `w.a`, then `w.a = C(101)` and
`print("end", w.a.id, w.b.id)`. These runs were made on 2026-12-10 with
the pinned nightly; the two levels print the same in every row:

| Program, in `tests/conformance/ownership/` | Pin prints | Model prints |
|---|---|---|
| `assign_field_loop_stored_again_after`, one iteration, `w.a = C(102)` | `in 1`, `drop 1`, `drop 102`, `drop 102`, `end 101 2`, `drop 101`, `drop 2` | `in 1`, `drop 1`, `drop 102`, `end 101 2`, `drop 101`, `drop 2` |
| `assign_field_loop_stored_again_after_twice`, two iterations, `w.a = C(100 + c1)` | `in 1`, `drop 1`, `drop 101`, `in 101`, `drop 101`, `drop 102`, `drop 102`, `end 101 2`, `drop 101`, `drop 2` | `in 1`, `drop 1`, `in 101`, `drop 101`, `drop 102`, `end 101 2`, `drop 101`, `drop 2` |

The pin destroys the value stored in the last iteration twice, and in
the second program also destroys `C(101)` at the end of the first iteration,
reads it in the next (`in 101`) and destroys it again. It warns that the
store in the loop is never used. `w.b` is destroyed once. The pin
destroys each value once, as the model prints, with
`print("mid", w.a.id)` between the loop and the second store, which is
`assign_field_loop_read_before_stored_again` in the suite, and
`assign_field_loop_read_before_stored_again_twice` for the second
program, and for a whole local `x` in place of `w.a`. The fixed compiler destroys each value
once here too, for the reasons below; the model is unchanged. The draft
comment in [compiler-bugs/d0018.json](compiler-bugs/d0018.json) adds this
shape, which the tests of modular/modular#7801 do not name.

## Evidence

The fixed compiler destroys each value once: an old `w.a` after its last
use, and the rest of `w` where the loop is left, by its test, a `break` or
a `return`. The pin itself does so in the close variants, at both levels:

| Variant | Pin prints, correctly |
|---|---|
| a read of `w.a` after the loop, three iterations | `drop 1`, `drop 10`, `drop 11`, `end 12`, `drop 12`, `drop 2`, `done` |
| a read of `w.b` after the loop | `drop 1`, `drop 10`, `drop 11`, `end 2`, `drop 12`, `drop 2`, `done` |
| `assign_field_loop_return` with a read of `w.a` after the loop, which the `return` skips | `drop 1`, `drop 10`, `drop 11`, `drop 2` |
| a read of `w.a` before the store, `ownership/assign_field_loop` in the suite | `it 1`, `drop 1`, `it 10`, `drop 10`, `it 11`, `drop 11`, `drop 12`, `drop 2`, `end` |
| the first program with `print("b", w.b.id)` before the store | `drop 1`, `b 2`, `it 10`, `drop 10`, `b 2`, `it 11`, `drop 11`, `drop 2`, `end` |
| the first program with `print("b", w.b.id)` after `print("it", w.a.id)` | `drop 1`, `it 10`, `b 2`, `drop 10`, `it 11`, `b 2`, `drop 11`, `drop 2`, `end` |
| the first program with `print("top")` first in the body and `print("end", w.b.id)` after the loop | `drop 1`, `top`, `it 10`, `drop 10`, `top`, `it 11`, `end 2`, `drop 11`, `drop 2` |
| `w` assigned whole in the loop | `drop 1`, `drop 2`, `drop 10`, `drop 20`, `drop 11`, `drop 21`, `end`, `done` |
| `w` a `mut` parameter, read by the caller after the call | `drop 1`, `drop 10`, `drop 11`, `end g`, `after g 12`, `drop 12`, `drop 2`, `done` |

The third row takes the same path as `assign_field_loop_return` and
prints what the model prints for it: a read after the loop that never runs
changes what the pin destroys. On every row the model prints what the pin
prints, and the "first program" is `assign_field_loop_unused_after`; the
first two rows use the local `w` of the table above. Modular accepted the bug as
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

The comment for modular/modular#7759, with the two shapes that it and
modular/modular#7801 lack, the early `return` and the field stored again
after the loop, is stored in full in
`upstream.draft_text` of [compiler-bugs/d0018.json](compiler-bugs/d0018.json),
for the human. The sibling field destroyed on every iteration is already
in the report, whose `double_free.mojo` stores into one field of a struct
whose `List` field the loop never touches.
