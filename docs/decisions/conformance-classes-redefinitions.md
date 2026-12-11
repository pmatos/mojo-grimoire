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
conventions differ but are of one kind, such as `imm` and `mut`. When
their results differ in type but do not tell the two apart
([semantics-subset.md](semantics-subset.md)), it is "redefinition of
function 'F', cannot overload on return type" instead, whether their conventions are the same
or only of one kind; the human ruled on 2026-12-10 that it is
`duplicate` too, matched whole (#761); the rejected alternative was a
new class. The compiler reports a function's
at its declaration, and a method's with the
struct's members, before them, after every free function's body and every
struct's own declaration
([the type phase's order](semantics-error-order-types.md)). A
`@fieldwise_init` struct with an explicit `__init__` that repeats the
initializer it synthesizes is "'S' has an explicitly declared fieldwise
initializer", which the compiler reports when it resolves the struct's
declaration, after its fields and before any body
([semantics-subset.md](semantics-subset.md#outside-the-subset)). The
human ruled on 2026-12-02 that these three, the identical signature,
the argument conventions and the fieldwise initializer, are `duplicate`,
matched whole,
as the model reports them (#319, #449); the rejected alternative was a
new class. Where the pin crashes on such an initializer with `mut`
parameters, the model rejects it so too, as the fixed compiler would
(D-0016).

A second initializer of one signature, two `__init__`s whose parameters
but the `out` ones match in type and in the kind of their convention, is a
redefinition too: the compiler reports it when it resolves the struct's
declaration, before its fields' types and any body, and the checker reports
`duplicate` there, at the second of the two, once each earlier initializer
is checked whole, its receiver, its parameters' types, conventions and
names (`checkInits`, #419, #882). This is the class the human ruled for the
message on 2026-12-02 (#319). Two destructor declarations of one struct,
`__deinit__` and its older name `__del__` alike, are
"redefinition of function '__deinit__' with identical signature", or
"cannot overload on argument conventions", which `diagnostics.json` maps to
`duplicate` (#364). The compiler reports it at the second declaration,
after that declaration's own shape holds; the model reports the first
failure in source order at the struct, where it resolves the declaration,
which is the same class
([semantics-error-order-types.md](semantics-error-order-types.md#resolving-a-structs-declaration)).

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
