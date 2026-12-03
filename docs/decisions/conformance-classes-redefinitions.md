# Current decisions: conformance, redeclaration diagnostics

This page continues [the error classes](conformance-classes.md) with the
compiler messages mapped to `duplicate`.

A variable declared again in its scope, by `var` or `ref`, is
"invalid redefinition of 'V'". `diagnostics.json` maps it, matched
whole, to `duplicate`, as the model reports it (#134). The compiler
reports it after the initializer's own errors and before the initializer's
conversion to a declared type
([semantics-error-order.md](semantics-error-order.md#the-order-inside-declarations-and-literals)).

Two functions, or two methods of one struct, whose parameters match are
"redefinition of function 'F' with identical signature", or "redefinition
of function 'F', cannot overload on argument conventions" when their
conventions differ but are of one kind, such as `imm` and `mut`. A
`@fieldwise_init` struct with an explicit `__init__` that repeats the
initializer it synthesizes is "'S' has an explicitly declared fieldwise
initializer", which the compiler reports when it resolves the struct's
declaration, after its fields and before any body
([semantics-parser.md](semantics-parser.md#outside-the-subset)). The
human ruled on 2026-12-02 that all three are `duplicate`, matched whole,
as the model reports them (#319, #449); the rejected alternative was a
new class. Where the pin crashes on such an initializer with `mut`
parameters, the model rejects it so too, as the fixed compiler would
(D-0016).
