# Feature: what the syntax accepts

A feature of the rule loop (#1600)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
The human ruled on 2026-12-17 that the issues below, each one program on
which the model and the compiler disagree, are closed into this feature.

## Hypothesis

A first guess, to be tested by the probes, not yet confirmed:

The program text the compiler reads, with its line numbers for syntax errors, docstrings at every indentation it accepts, and the statements it allows at file scope.

## Probes

The `iNNNN` programs are the examples of the folded issues, copied as
they were; none is recorded yet. Step 1 of the loop adds probes that try
to break the hypothesis.

## Folded issues

- #897, Read x: T = e for a declared x as an annotated assignment: no whole program; its examples are still to be written as probes
- #981, Read a struct's and a field's docstrings at the compiler's other indentations: no whole program; its examples are still to be written as probes
- #1007, Read a function's docstring at the compiler's other indentations: no whole program; its examples are still to be written as probes
- #1008, Read a module's docstring, as the compiler does: no whole program; its examples are still to be written as probes
- #1206, Report the compiler's line for malformed constructs at file scope: no whole program; its examples are still to be written as probes
- #1207, Report the compiler's line for a bracket left open in a body: no whole program; its examples are still to be written as probes
- #1208, Accept a top-level pass, as the compiler does: no whole program; its examples are still to be written as probes

## Disagreements found later

- `ternary_getter`: `var z = mr[[m[ys]]] if len(xs) > 5 else ys[0]`, a
  conditional expression, is a syntax error in the model. Found in the
  review of the late getters that invalidate references (#1582).
- `in_list_literal`: `print(m[xs] in [xs[0]])`, the `in` operator, is a
  syntax error in the model. Found in the same review.
