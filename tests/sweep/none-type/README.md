# Feature: the type `NoneType`

A feature of the rule loop (#1907)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): the
type `NoneType` of the prelude, which a call of a C function that gives nothing
has as its result ([c-calls](../c-calls/README.md)).

In one sentence: `NoneType` is a struct of the library with one value, to which
`None` converts, and it is not the type that `None` and the call of a function
without a result have.

## Rule

1. **Making one.** `NoneType()` and `NoneType(None)` give the value. Anything
   else in the brackets, another `NoneType` included, is `noMatchingInit`.
2. **Converting to it.** Where a `NoneType` is expected, `None` and the call of a
   function without a result convert to it: in a declaration, an argument, a
   default value, a field, a constant, a result, and an element of a list, an
   array, a tuple or a dictionary.
3. **Converting it.** A `NoneType` does not convert to `None`: a function
   without a result that returns one is `typeMismatch`. It converts to every
   `Optional[T]`, as `None` does, and gives the empty one. So does
   `Optional[NoneType] = NoneType()`. `Optional(NoneType())` without the type
   holds the value. The call that gives the `None` or the `NoneType` runs first.
4. **A function with the result `NoneType`** must return on every path, or it is
   `missingReturn`. A bare `return` is enough.
5. **What it can do.** It prints `None`, in `repr` too. It is copied, moved and
   made without arguments, takes no memory, and conforms to `Copyable`,
   `Movable`, `ImplicitlyCopyable`, `Defaultable`, `Writable`,
   `RegisterPassable`, `TrivialRegisterPassable` and `Deinitable`. It has no
   operators, not `is None` either, and is no condition: `missingMethod`.
   It does not hash.
6. **Its name** is `std.builtin.none.NoneType`. `type_of(f())` of a function
   without a result is another type.

## Probes

`NAME.cases.json` lists the body of each probe, and `NAME.template` the
declarations they share.

## Status

Steps 1 to 4 of the loop are done, and the model agrees on every probe. The type
is a struct written in Mojo
([MojoGrimoire/Parse/NoneSource.lean](../../../lean/MojoGrimoire/Parse/NoneSource.lean)).

Not followed yet: a call of `f() -> None` whose result becomes an empty `Optional` of
a type that holds references. The model leaves that call out.
