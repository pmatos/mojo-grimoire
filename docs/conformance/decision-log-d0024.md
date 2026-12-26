# D-0024 in detail: text after a one-line block is dropped

This page holds the programs and the evidence for
[D-0024](decision-log.md#d-0024-text-after-a-one-line-block-is-dropped-provisional).
The decision log keeps only the summary, so that it stays within the
file-size budget.

## Summary

- Date: 2026-12-10 for a further-indented line after a one-line `if`, `elif` or
  `else`; 2026-12-26 for the rest
- Mojo release and commit: nightly 1.3.0.dev2026111905 (D-0007) for the first,
  nightly 1.4.0.dev2026121305 (D-0025) for the rest
- Program: none in the suite, since the model rejects these programs as a
  syntax error, which the suite does not compare. They are in
  `tests/parse/syntax_dropped.cases.json`, recorded as accepted by the compiler and
  excused by this entry, and `#guard` tests in
  `lean/MojoGrimoireTest/Parse/OneLineBlockIndent.lean` pin the rejection
  ([programs](#programs)).
- Compiler: when the body of an `if`, `elif`, `else`, `comptime if`, `try`,
  `except`, `case`, `guard … else` or nested `def` stands on the line of its colon,
  drops what follows the body's last complete statement, on that line and on
  lines indented further, without an error ([detail](#compiler)).
- Model: rejects the program.
- Classification: compiler bug, ruled by the human on 2026-12-10 (#930) for
  deeper lines after `if`, `elif` and `else`, and on 2026-12-26 (#1600) for all of
  it: "Yes, that sounds like a compiler bug." Provisional.
- Decision and rationale: the fixed compiler rejects the text with
  "statements must start at the beginning of a line", or a deeper line with
  "statement indentation must match the rest of the block; adjust to
  align", as the pin does after a one-line `while` or `for`
  ([evidence](#evidence)). The model did so already.
- Upstream report: not filed; [the draft](compiler-bugs/issue-1600-dropped-text.json),
  which covers [the older one](compiler-bugs/d0024.json) too, awaits the human.

## Programs

The reproducer of the first ruling:

```mojo
def main():
    if True: print(1)
        print(2)
    print(3)
```

That of the second:

```mojo
def main():
    var a = 1
    var b = 2
    var sum = 0
    if a < b: sum = a b
    print(sum)
```

Their variants are in the [tables below](#compiler). The `#guard` tests pin
the model's rejection of the first one and of its `elif`, `else` and
two-line variants.

## Compiler

### On the line of the body

Recorded with the pinned nightly 1.4.0.dev2026121305 for the
[syntax probes](../../tests/sweep/syntax/README.md), point 4. `sl_if` and the
names like it are those of `tests/parse/syntax_dropped.cases.json`.

| Shape | Pin |
|---|---|
| `if a < b: sum = a b` with 1 in `a` (the second reproducer) | `sum` is 1 |
| `if True: print(1) print(2)`, and so for `else`, `comptime if`, `try` and a nested `def` | `1` (`sl_if`, `sl_else`, `sl_ctif`, `sl_try`, `sl_def`) |
| `case 1: print(1) print(2)` | `1` (`case_same`) |
| `guard o else: return 1 2` | returns 1 (`guard_same`) |
| `if False: print(1) else: print(2)` | nothing: the `else` is lost (`sl_else_same_line_f`) |
| `if True: print(1) print(2); print(3)` | `1` (`sl_semi`) |
| `if True: print(1) ) = 3` | `1`: the text is not parsed (`sl_if_junk`) |
| `if True: return 0 0` in `main` | the error of `return 0`, "cannot implicitly convert" (`sl_ret`) |
| the same after a one-line `while`, `for`, `with` or `finally` | "statements must start at the beginning of a line" |
| after a one-line `def` at the top level or in a struct | "unknown tokens at the end of a declaration" |

### On deeper lines

A one-line `comptime if`, `try`, `except`, `case`, `guard … else` and nested `def`
lose deeper lines as `if` does (`mb_with_deeper`, `ma_try_1line_deeper`,
`mb_except_deeper`, `case_deeper`, `guard_deeper`, `ma_def_1line_deeper`).

These runs were made on 2026-12-10 with the pinned nightly
1.3.0.dev2026111905, with `mojo build` at the default level and at `-O0`;
both levels agree on every program:

| Shape | Pin |
|---|---|
| the reproducer | `1`, `3` |
| `if x == 1: x = 5` with `x = 0`, then the deeper `print(2)` | `3` |
| the same with `;` after `print(1)` | `1`, `3` |
| `if x == 1: print(1)` with `x = 0`, the deeper line, then `else: print(5)` | `5`, `3` |
| `elif x == 0: print(4)`, then the deeper line | `4`, `3` |
| `else: print(4)`, then the deeper line | `4`, `3` |
| two deeper lines, `if x == 0: print(1)` with `x = 0` | `1`, `3` |
| a third line deeper still | `1`, `3` |
| the deeper line a call of an undefined name | `1`, `3` |
| the deeper line `print(2 +`, unclosed | `1`: it swallows `print(3)` too |
| the deeper line `; print(2)` | `1`, `2`, `3`: it joins the `if`'s block |
| the deeper line `@@@ ???` | "unexpected character" at the first `?`: the line is read into tokens, not parsed |
| a one-line `while`, then the deeper line | "statement indentation must match the rest of the block; adjust to align" |
| a one-line `for`, then the deeper line | the same |
| a multi-line `if` block, then a deeper line | the same |
| a one-line `try`, then the deeper line | "expected 'except' or 'finally' block" |
| a one-line `def` body, then the deeper line | "unknown tokens at the end of a declaration" |

The one-line `try` of this table has no `except` after it. The model rejects every
program of both tables as a syntax error, except the `; print(2)` row, where the
deeper line joins the block (#906).

## Evidence

The fixed compiler rejects the text on the body's line with "statements must start
at the beginning of a line", and a deeper line with "statement indentation
must match the rest of the block; adjust to align":

- the pin gives that error for the same line after a one-line `while` or
  `for`, and inside a multi-line `if` block;
- the blocks that skip the text skip it unchecked, so a call of an undefined
  name, an unclosed parenthesis or `) = 3` there builds, which cannot be
  intended;
- a missing operator, as in `sum = a b`, gives a program that builds and
  computes something else.

So the human ruled on 2026-12-10 that this is a compiler bug for deeper lines
after `if`, `elif` and `else` (#930), and on 2026-12-26 for all the text that is
dropped (#1600): the model keeps rejecting the program. The rejected
alternatives were a fixed compiler that runs the line as part of the block, and
following the pin.
The rulings are provisional, until the human has discussed it with Modular.

The draft report is stored in full in `upstream.draft_text` of
[compiler-bugs/issue-1600-dropped-text.json](compiler-bugs/issue-1600-dropped-text.json).
The older draft, in [compiler-bugs/d0024.json](compiler-bugs/d0024.json), has the
deeper lines only.
