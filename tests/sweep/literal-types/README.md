# Feature: the type of a literal

A feature of the rule loop (#1598)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
The human ruled on 2026-12-17 that the issues below, each one program on
which the model and the compiler disagree, are closed into this feature.

## Hypothesis

A first guess, to be tested by the probes, not yet confirmed:

A literal takes its type from what is expected of it; with nothing expected, from its elements; and it converts where the compiler converts it (one-element literals, list operands, conditions).

## Probes

The `iNNNN` programs are the examples of the folded issues, copied as
they were; none is recorded yet. Step 1 of the loop adds probes that try
to break the hypothesis.

## Folded issues

- #138, Convert later literal elements to the first element's type in List[T]([...]), as the compiler does: `i138`
- #166, Compare two one-element literals as arrays, as the compiler does: no whole program; its examples are still to be written as probes
- #760, Type an untyped literal of a list transfer and a list literal: `i760`
- #936, Merge the types of a list literal of function values as the compiler does: `i936`
- #1255, Use a Bool returned through an out parameter of __bool__ in and and or: `i1255`
- #1428, Accept a list literal on the right of +, += and a compared list operation: no whole program; its examples are still to be written as probes
- #1511, Accept an integer literal as the condition of if and while: no whole program; its examples are still to be written as probes
