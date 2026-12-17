# Feature: members, receivers and subscripts as places

A feature of the rule loop (#1599)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
The human ruled on 2026-12-17 that the issues below, each one program on
which the model and the compiler disagree, are closed into this feature.

## Hypothesis

A first guess, to be tested by the probes, not yet confirmed:

A field, a method, a subscript with a getter and a setter, and an `out` receiver are places that the compiler reads and writes through the struct's members, whatever value they are reached from.

## Probes

The `iNNNN` programs are the examples of the folded issues, copied as
they were; none is recorded yet. Step 1 of the loop adds probes that try
to break the hypothesis.

## Folded issues

- #198, Treat a subscript of a struct as a place with a getter and a setter, as the compiler does: no whole program; its examples are still to be written as probes
- #206, Read a field or method of a value that is not a place: no whole program; its examples are still to be written as probes
- #230, Accept len of a struct that conforms to Sized, as the compiler does: `i230`
- #639, Follow the compiler on an out method whose self is declared with a type: no whole program; its examples are still to be written as probes
- #859, Resolve a method by how its call is written: a subscript's setter, an operator method by name: `i859`
- #1227, Accept an initializer's out receiver under a name other than self: `i1227`
- #1230, Use an out parameter's declared result type in methods, defaulting to None: `i1230`
