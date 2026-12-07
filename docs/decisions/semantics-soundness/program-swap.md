# Expressions under the elaborated program

The induction planned for #38 compared the source check with the elaborated
check under a single program. The expression checks read only the
program's declarations: each function, struct and method, with its
name, parameters and result. Elaboration keeps the declarations and
rewrites only bodies. So checking any expression under `elabProgram p`
is the same action as under `p`, on every state, errors included
(`SwapPreservation.checkExprAs_eq`, and the other functions of its
mutual block). Lean cannot derive a functional induction principle for
that block. So the proof is a strong induction on the measure the block
recurses on, five times the size plus the level
(`SwapPreservation.SwapBelow`). What remains is the difference between
the expressions, source `e` against `elabExpr e`, and the hidden
temporary bindings. The relation that leaves the hidden bindings out,
and the exact positions where releases may appear, are in
[hidden-cells.md](hidden-cells.md). The induction over operand forms
that would use them is not proved: the human ruled on 2026-12-07 that the general case is tested, not proved (ADR-2026-12-07-0953).

The planned induction over operand forms proves acceptance, not
the same error. On a program that the source rejects, the type tier of
an elaborated body can fail with a different error class:

- `implicitCopy` for `typeMismatch`, `noMatchingInit`, `missingMethod`
  or `notPrintable`;
- `unknownVariable` for `missingMethod`;
- `invalidType` for `typeMismatch`.

These pairs occur in 13 corpus files. A fourteenth, `notAReference` for
`escapingReference` in `tests/conformance/rejected/temporary_origin_returned_call.mojo`,
came from a returned call with releases around it, and #580 removed it
([References to calls with releases](ref-targets.md)). A site that catches an error, such
as `typeFirst` or `lateErrors`, needs only the class it catches to agree.

Whether a value is used by value (`byValueIn`), and so whether a
parameter takes its argument by value (`passedByValue`), reads only
whether a struct is register-passable, which elaboration keeps
(`SwapPreservation.byValueIn_eq`, `passedByValue_eq`).
