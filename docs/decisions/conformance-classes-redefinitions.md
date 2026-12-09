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
conventions differ but are of one kind, such as `imm` and `mut`. The
compiler reports a function's at its declaration, and a method's with the
struct's members, before them, after every free function's body and every
struct's own declaration
([the type phase's order](semantics-error-order-types.md)). A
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

A struct whose values a trait makes copyable, `Copyable`,
`ImplicitlyCopyable` or `TrivialRegisterPassable`, gives them the method
`copy`, so a field named `copy` is "invalid redefinition of 'copy'", which
`diagnostics.json` maps, matched whole, to `duplicate`, as the model does
(#429). The compiler reports it when it resolves the struct's declaration,
even when nothing copies a value, before the struct's other methods and
every body, and after its fields, its initializers' signatures, the
fieldwise repeat and the structs its list fields resolve
([semantics-error-order-types.md](semantics-error-order-types.md#resolving-a-structs-declaration)).
A struct that only moves has no `copy` method: its field named `copy` is
accepted, and `p.copy()` calls the field, which has no `__call__`,
`missingMethod` (#196). A field named `__copyinit__`, `__moveinit__`,
`__del__` or `__deinit__` is accepted, and a method `copy` the struct
writes its own is an overload that changes nothing (#164).
