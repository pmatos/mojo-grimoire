# D-0024 in detail: a further-indented line after a one-line `if`, `elif` or `else`

This page holds the programs and the evidence for
[D-0024](decision-log.md#d-0024-a-further-indented-line-after-a-one-line-if-elif-or-else-is-skipped-provisional).
The decision log keeps only the summary, so that it stays within the
file-size budget.

## Summary

- Date: 2026-12-10
- Mojo release and commit: nightly 1.3.0.dev2026111905 (D-0007)
- Program: none in the suite, since the model rejects these programs as a
  syntax error, which the suite does not compare; `#guard` tests in
  `lean/MojoGrimoireTest/Parse/OneLineBlockIndent.lean` pin the rejection
  ([programs](#programs)).
- Compiler: accepts a line indented further than a one-line `if`, `elif`
  or `else` block before it, and never parses, checks or runs it
  ([detail](#compiler)).
- Model: rejects the program.
- Classification: compiler bug, ruled by the human on 2026-12-10 (#930),
  provisional.
- Decision and rationale: the fixed compiler rejects the line with
  "statement indentation must match the rest of the block; adjust to
  align", as the pin does after a one-line `while` or `for`
  ([evidence](#evidence)). The model did so already.
- Upstream report: not filed; [the draft](compiler-bugs/d0024.json)
  awaits the human.

## Programs

The reproducer:

```mojo
def main():
    if True: print(1)
        print(2)
    print(3)
```

Its variants are in the [table below](#compiler), each changing one
thing; the summary says why none is in the suite. The `#guard` tests pin
the model's rejection of the reproducer and of the `elif`, `else` and
two-line variants.

## Compiler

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

The model rejects every program in the table as a syntax error. For the
one-line `for` and `try` rows, it rejects the one-line form itself,
which it does not read. The `; print(2)` row, where the
deeper line joins the block, is #906's question, not this entry's.

## Evidence

The fixed compiler rejects the deeper line with "statement indentation
must match the rest of the block; adjust to align":
- the pin gives that error for the same line after a one-line `while` or
  `for`, and inside a multi-line `if` block;
- only a one-line `if`, `elif` or `else` skips the line, and it skips it
  unchecked, so a call of an undefined name or an unclosed parenthesis
  there builds, which cannot be intended.

So the human ruled on 2026-12-10 that this is a compiler bug (#930): the
model keeps rejecting the program. The rejected alternatives were a fixed
compiler that runs the line as part of the block, and following the pin.
The ruling is provisional, until the human has discussed it with Modular.

The draft report is stored in full in `upstream.draft_text` of
[compiler-bugs/d0024.json](compiler-bugs/d0024.json).
