# Feature: which error is reported first

A feature of the rule loop (#1595)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
The human ruled on 2026-12-17 that the issues below, each one program on
which the model and the compiler disagree, are closed into this feature.

## Hypothesis

A first guess, to be tested by the probes, not yet confirmed:

The compiler reports errors phase by phase (names, types, ownership), and within a phase in the order it visits the program; an error inside an operand comes before an error of the operation that uses it.

## Probes

The `iNNNN` programs are the examples of the folded issues, copied as
they were; none is recorded yet. Step 1 of the loop adds probes that try
to break the hypothesis.

## Folded issues

- #887, Report a no-match overloaded call bound by ref as noMatchingInit: `i887`
- #942, Type the whole value of None = e before the name: no whole program; its examples are still to be written as probes
- #1031, Report a free function's origin error before a later struct's own errors: no whole program; its examples are still to be written as probes
- #1135, Report an unknown callee in a ref binding as unknown, not notAReference: `i1135`
- #1217, Resolve a repeated free function's error at a call before its declarations: `i1217`
- #1276, Report the fieldwise initializer of a recursive struct before its recursion, as the compiler does: `i1276`
- #1419, Report a missing Comparable order after every type-phase error: `i1419`
- #1420, Report an implicit copy inside a setter's index call: `i1420`
- #1426, Report a late subscript's copy in order inside List[T](…) and Int(…): no whole program; its examples are still to be written as probes
- #1429, Report the compiler's first error beside a one-element literal: no whole program; its examples are still to be written as probes
- #1479, Check a nested assignment index before reporting an unknown field: `i1479`
- #1512, Check the value assigned to an undeclared name before the name: no whole program; its examples are still to be written as probes
- #1515, Check integer lane and nested index errors before an earlier print misfit: `i1515`
- #1524, Check a call on an indexed collection element before rejecting its ref binding: `i1524`
- #1537, Prioritize a missing getter argument over a wrong index type: `i1537`
- #1543, Establish diagnostic priority for mutually dependent getter annotations: no whole program; its examples are still to be written as probes
- #1544, Report a bad argument to a declared function before rejecting its ref binding: `i1544`
