# Expressions under the elaborated program

The induction for #38 compares the source check with the elaborated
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
temporary bindings.

The induction that remains, over operand forms, proves acceptance, not
the same error. On a program that the source rejects, the type tier of
an elaborated body can fail with a different error class:

- `implicitCopy` for `typeMismatch`, `noMatchingInit`, `missingMethod`
  or `notPrintable`;
- `unknownVariable` for `missingMethod`;
- `invalidType` for `typeMismatch`;
- `notAReference` for `escapingReference`.

These pairs occur in 14 corpus files. A site that catches an error, such
as `typeFirst` or `lateErrors`, needs only the class it catches to agree.

These facts depend on code that open PRs change. #566 changes
`passedByValue`, which `typePlace`, `locationArgs`, `passLeft`,
`methodCall` and `passExprArg` read. #552 changes `locOfAs`,
`locationArgs` and `methodCall`. When either PR lands, the matching swap
lemmas need its declarations-only facts.
