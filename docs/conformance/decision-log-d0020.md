# D-0020 in detail: a struct local declared in a nested block and filled field by field

This page holds the programs and the evidence for
[D-0020](decision-log.md#d-0020-a-struct-local-declared-in-a-nested-block-and-filled-field-by-field-crashes-the-compiler-provisional).
The decision log keeps only the summary, so that it stays within the
file-size budget.

## Summary

- Date: 2026-12-10
- Mojo release and commit: nightly 1.3.0.dev2026111905 (D-0007)
- Program: none in the suite, since the pin cannot build these programs;
  `#guard` tests in `lean/MojoGrimoireTest/Parse/FieldByFieldNested.lean`
  pin the model's output ([programs](#programs)).
- Compiler: crashes, or at `-O0` reports "operand #0 does not dominate
  this use", on a struct local declared without a value inside a loop or
  `if` body and filled field by field ([detail](#compiler)).
- Model: runs it as the pin runs the same loop with `p` assigned whole;
  a local left partly built is rejected as `partiallyDestroyed` (D-0003).
- Classification: compiler bug, ruled by the human on 2026-12-10 (#793),
  provisional.
- Decision and rationale: the fixed compiler builds these programs and
  runs them as the pin runs the neighbouring shapes it builds
  ([evidence](#evidence)). The model did so already.
- Upstream report: not filed; [the draft](compiler-bugs/d0020.json)
  awaits the human.

## Programs

`Pair` is `@fieldwise_init struct Pair(Movable)` with two `Int` fields,
`x` and `y`. The reproducer:

```mojo
def main():
    var i = 0
    while i < 2:
        i += 1
        var p: Pair
        p.x = 1
        p.y = 2
        print(p.x, p.y)
    print(i)
```

The pin crashes on most affected programs, and where its default
level builds one, `-O0` rejects it. The recorder therefore cannot use
these programs. The `#guard` tests of
`lean/MojoGrimoireTest/Parse/FieldByFieldNested.lean` pin the model's
outcome on the affected shapes below that it reads. In the corresponding
`for` loop with the pair assigned whole, both compiler levels print
`1 2` twice, recorded in `tests/conformance/loops/range_assign_whole.mojo`
for #1029.

## Compiler

The compiler runs were made on 2026-12-10 with the pinned nightly
1.3.0.dev2026111905, with `mojo build` at the default level and at `-O0`:

| Shape | Default level | `-O0` | Model |
|---|---|---|---|
| the reproducer, complete at the end of a `while` body | crashes | crashes | `1 2`, `1 2`, `2` |
| the same with an `if` between the two fields (#793) | crashes | crashes | `1 2`, `1 2`, `2` |
| the same in a `for _ in range(2)` loop | crashes | crashes | `1 2`, `1 2` (#1029) |
| the same with `String` fields | crashes | crashes | outside the subset (a string literal outside `print`) |
| complete in an `if` body that ends in `return` | crashes | dominance error | `1` |
| complete in an `if` body with no `return` | `1 2`, `0` | dominance error | `1 2`, `0` |
| partly built (`p.x` only) at a `return` from an `if` body | crashes | dominance error | `partiallyDestroyed` |
| partly built at a `break` | crashes | crashes | `partiallyDestroyed` |
| declared at the top of `main`, filled field by field | `1 2` | `1 2` | `1 2` |
| declared in the loop, assigned whole, `p = Pair(1, 2)` | `1 2`, `1 2`, `2` | the same | the same |
| declared before the loop, filled inside it | `1 2`, `1 2`, `2` | the same | `partiallyDestroyed` (D-0003) |

A crash is a segmentation fault with no diagnostic: in
`mlir::detail::OperandStorage::OperandStorage` under
`mlir::Operation::create` for the loop shapes, and in
`mlir::Operation::fold` for the `if` shapes at the default level. The
dominance error is "operand #0 does not dominate this use", at the `if`,
then "failed to run the pass manager".

On 2026-12-16 the same programs ran on the nightly 1.4.0.dev2026121305. Three
results differ:

| Shape | Default level | `-O0` |
|---|---|---|
| the loop shapes | crash in `mlir::Value::getDefiningOp` | the same |
| complete in an `if` body that ends in `return` | `1` | dominance error |
| partly built at a `break` | `1` | `1` |

The model still rejects the last one as `partiallyDestroyed` (D-0003).

## Evidence

The fixed compiler builds these programs:
- a crash with no diagnostic cannot be intended;
- the pin builds and runs the same loop with `p` assigned whole, and the
  same struct filled field by field at the top of `main` with no loop,
  and prints what the model prints for each;
- the one shape the pin's default level builds, in an `if` body with no
  `return`, prints what the model prints, while `-O0` rejects it, which no
  fixed compiler would do.

A local left partly built at the end of its block is rejected, as D-0003
rules for every variable that ends with only some of its fields set.

So the human ruled on 2026-12-10 that this is a compiler bug (#793): the
model stays as it is, with a decision-log entry, Lean tests and an
Appendix A entry. The rejected alternative was an upstream draft only,
with no decision-log entry, as for #846. The ruling is provisional, until
the human has discussed it with Modular.

For the human: a fix planned on modular/modular#7785 would reject any
store to a field of a value never initialized, and so these programs; the
record's `upstream.notes` give the detail. This entry does not re-rule
that.

The draft report is stored in full in `upstream.draft_text` of
[compiler-bugs/d0020.json](compiler-bugs/d0020.json).
