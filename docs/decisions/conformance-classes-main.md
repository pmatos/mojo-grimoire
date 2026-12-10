# Current decisions: conformance, the entry point

This page continues [the error classes](conformance-classes.md) with the
compiler messages of a program's `main`.

A program with no free function `main`, such as one of structs alone or
one whose `main` is a method, is "module does not contain a 'main'
function". The human ruled on 2026-12-10 that `diagnostics.json` maps it
to `noMain`, matched whole by `^module does not contain a 'main'
function$` (#319); the rejected alternative was a new class. The pattern
writes `'main'` out rather than a name slot, so a program that the suite
records with this message would fail the check that a message quoting a
name reaches a pattern with a name slot (#271). The suite's programs each
have a `main`, so the programs of the message are in the probe sweep
(`tests/sweep/p96/g3` and `tests/sweep/nomain/`). The compiler reports it
after the errors of the bodies' types, names and flow, and before a
constant index out of bounds, as the model does
([the order of errors](semantics-error-order.md)).

The messages that refuse a shape of `main` ("'main()' does not accept
arguments; remove them", "'main()' does not return a value; remove the
return type") have no pattern: the specification reports one class,
`noMain`, for a `main` of any shape but no parameters and no result, and
a pattern would claim a distinction it does not draw. Two `main`s of one
signature are "redefinition of function 'main' with identical
signature", and two that differ only in their results "redefinition of
function 'main', cannot overload on return type", both `duplicate`
([redeclaration diagnostics](conformance-classes-redefinitions.md)). A
second `main` with parameters after `main()` is `duplicate` in the
model, where the compiler reports the shape error, which the
specification classes as `noMain` (#852).
