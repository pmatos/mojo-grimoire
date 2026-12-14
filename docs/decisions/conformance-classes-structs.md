# Current decisions: conformance, classes of error of struct declarations

This page continues [conformance-classes.md](conformance-classes.md) with
the classes of errors reported at a struct's declaration.

## Initializers without an out receiver

An initializer written as `def __init__(self)` gets `__init__ method
must return Self type with 'out' argument`. The receiver must be
`out self`, so `diagnostics.json` maps this message, matched whole, to
`invalidSelf`, the class of a bad receiver (`initReceiver`, #757).
The word `out` in quotes is fixed by the language.

## Copyable structs whose fields cannot be copied

The compiler synthesizes the copy initializer of a struct that declares
`Copyable` from its fields, and rejects the struct at its declaration,
even when nothing copies it, when a field cannot be copied: "cannot
synthesize copy constructor because field 'F' has non-copyable type
'T'". For `ImplicitlyCopyable` it rejects a field that cannot be copied
implicitly, such as a `List[Int]` or a `Copyable` struct: "cannot
synthesize implicit copy constructor because field 'F' has
non-implicitly-copyable type 'T'". The error points at the first such
field. A struct's copyability is what it declares, so a struct that holds
a rejected struct is not rejected for it, and a method `copy` that the
struct writes changes nothing. `diagnostics.json` maps both messages,
matched whole, to `uncopyableField`. The human ruled this on 2026-11-20
(#164). A hand-written copy initializer, `__init__(out self, *, copy:
Self)`, which the compiler accepts, is not yet parsed (#184).

Where this error comes among the compiler's is in
[semantics-error-order-types.md](semantics-error-order-types.md#the-order-of-the-type-phase).

Rejected: an existing class, `notCopyable` or `implicitCopy`, which would
merge an error at a struct's declaration with an error at a copy.

## Cycles of structs

The compiler rejects a struct that holds itself by value, directly or
through other structs, or through arrays alone, with "attempt to resolve
a recursive reference to declaration", after the struct's members. A
`@fieldwise_init` struct that synthesizes its initializer needs each
field's type to move: a field that leads, not through a list, back to the
struct itself, or to the struct that resolved it while that struct's own
members wait for it, is rejected at the field with "cannot synthesize
fieldwise init because field … has non-copyable and non-movable type"
([semantics-error-order-structs.md](semantics-error-order-structs.md#resolving-a-structs-declaration)).
`diagnostics.json` maps both to `recursiveStruct`; the rule is in
[semantics.md](semantics.md#the-static-checker) (#47). Any other cycle
with a list edge is accepted.

The nightly 1.3.0.dev2026111905 also rejected a struct on a cycle of list
and array edges with "field … has non-'Deinitable' type", in some cases
depending on which structs have a `__deinit__`, a compiler bug that the
model did not follow (D-0006, modular/modular#7398, and its
`@fieldwise_init` form D-0004). The nightly 1.4.0.dev2026121305 fixes
both, and the model follows it (#1394). Mojo 1.2.0 gave two more messages
for the `@fieldwise_init` forms, "invalid implicit move" and "invalid
call to '__init__': no candidates found", which have no pattern, since no
error of the model corresponds to them.

Rejected: mapping those two messages to `recursiveStruct`, which would
class a compiler bug as a rejection that the model agrees with.
