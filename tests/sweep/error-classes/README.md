# Feature: the class of each error

A feature of the rule loop (#1596)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
The human ruled on 2026-12-17 that the issues below, each one program on
which the model and the compiler disagree, are closed into this feature.

## Hypothesis

A first guess, to be tested by the probes, not yet confirmed:

Each compiler diagnostic maps to one class of the model; the class depends on what is wrong, not on how the program reached it.

## Probes

The `iNNNN` programs are the examples of the folded issues, copied as
they were; none is recorded yet. Step 1 of the loop adds probes that try
to break the hypothesis.

## Folded issues

- #186, Report a struct or list operand that fits no operator as typeMismatch, not implicitCopy: no whole program; its examples are still to be written as probes
- #310, Class a setter-only subscript assigned through a getter as missingMethod: no whole program; its examples are still to be written as probes
- #440, Give an origin that names no parameter the compiler's class, not invalidOrigin: no whole program; its examples are still to be written as probes
- #638, Classify a conformance that names a declaration which is not a trait: `i638_1`, `i638_2`
- #857, Reject a struct that lacks the requirements of a prelude trait it declares: `i857`
- #891, Report a field that a prelude type or trait lacks as unknownAttribute: no whole program; its examples are still to be written as probes
- #922, Report an assignment to Self in a method as immutablePlace: `i922`
- #933, Report a field or method of a function's name as unknownAttribute: `i933`
- #976, Reject a destructor that declares raises, as the compiler does: `i976`
- #1000, Reject a declaration named Self, as the compiler does: no whole program; its examples are still to be written as probes
- #1123, Reject a free function named __iadd__ that declares a result: `i1123`
- #1154, Report missing __mlir_bool__ for a non-Bool result of __bool__ in if and while: `i1154`
- #1166, Report print(Self) in a method as notPrintable, as for the struct name: `i1166`
- #1173, Classify the argument and receiver errors of __new__: `i1173`
- #1246, Report the other uses of the type List as the compiler does: List[Int].x, List = 1, print(List): no whole program; its examples are still to be written as probes
- #1248, Report an assignment to a struct's method used on its name, P.m = 1, as immutablePlace: `i1248`
- #1250, Report a member that a struct lacks, used on Self, as unknownAttribute: `i1250`
- #1285, Report an assignment to a list method name as immutablePlace: `i1285`
- #1389, Classify function names used where a type is required: `i1389`
- #1436, Reject an unnamed function-type parameter before a named one without a positional-only separator: `i1436`
- #1485, Classify missing and mismatched parameters of StringLiteral: `i1485`
- #1553, Classify a dynamic call argument inside a collection element type: `i1553`
- #1554, Classify None supplied as the element type of List or Array: no whole program; its examples are still to be written as probes
- #1557, Report a parameter's unbindable name at the comma before it: `i1557`
- #1565, Report a list as the index of an assigned Int element as typeMismatch: `i1565`
