# Feature: name resolution

A feature of the rule loop (#1597)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
The human ruled on 2026-12-17 that the issues below, each one program on
which the model and the compiler disagree, are closed into this feature.

## Hypothesis

A first guess, to be tested by the probes, not yet confirmed:

A name refers to the declaration that the compiler resolves for it at the point of use, whatever the order of declarations, and the prelude's names can be redeclared by the program.

## Probes

The `iNNNN` programs are the examples of the folded issues, copied as
they were; none is recorded yet. Step 1 of the loop adds probes that try
to break the hypothesis.

## Folded issues

- #790, Resolve a struct where an earlier body first refers to it: no whole program; its examples are still to be written as probes
- #839, Check an overloaded method's body with the first declaration of its name: no whole program; its examples are still to be written as probes
- #873, Check a struct's conformances where another struct's field names it: no whole program; its examples are still to be written as probes
- #926, Resolve Int and std that a struct or function of the program redeclares: no whole program; its examples are still to be written as probes
- #951, Check a struct's traits where a body first looks up a method that names it: no whole program; its examples are still to be written as probes
- #1297, Resolve structs reached inside function types of struct fields: `i1297`
- #1514, Resolve type names used as index operands on integers and collections: `i1514`
