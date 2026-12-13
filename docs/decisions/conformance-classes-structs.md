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
through other structs, with "attempt to resolve a recursive reference to
declaration", as it does a struct on a cycle of arrays alone whose structs
have a `__deinit__`. It rejects a struct on a cycle made only of list and
array edges with "field … has non-'Deinitable' type", except in the cases
above and some of those whose structs have a `__deinit__` (D-0006).
`diagnostics.json` maps both to `recursiveStruct`; the rule is in
[semantics.md](semantics.md#the-static-checker) (#47). On a cycle with no
list edge, such as a struct that holds an array of itself, the model
agrees. On a cycle with a list edge, the second message is a compiler bug,
modular/modular#7398, and the model accepts the program (D-0006, #136);
`known.json` lists those programs under D-0006, or under D-0004 for its
`@fieldwise_init` form.

Mojo 1.2.0 gave two more messages for cycles with `@fieldwise_init` that
the model accepts, the compiler bug D-0004: "invalid implicit move" and
"invalid call to '__init__': no candidates found". The pinned nightly
compiles those forms, and rejects only the one with the holder declared
first, with the non-'Deinitable' message. The two messages have no
pattern, since no error of the model corresponds to them.

Rejected: mapping those two messages to `recursiveStruct`, which would
class a compiler bug as a rejection that the model agrees with.
