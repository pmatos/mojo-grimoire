# Current decisions: conformance, classes of compile-time errors

This page continues [the classes of error](conformance-classes.md) with the
errors of [compile-time code](semantics-compile-time.md) (#1814). On
2026-12-23 the human left the choice of their names to the implementer. A
message gets a new class only where no older class says the same.

## New classes

| Class | The compiler's message |
|---|---|
| `unprovenConstraint` | invalid call to 'f': lacking evidence to prove correctness |
| `notMaterializable` | cannot materialize comptime value of type 'T' to runtime because it is not 'ImplicitlyCopyable' |
| `failedEvaluation` | function instantiation failed, with the note "failed to compile-time evaluate function call" |
| `transferFromConstant` | cannot transfer from a parameter expression |
| `invalidParameter` | parameters must always have a type; required positional parameter follows optional positional parameter |

- `unprovenConstraint` is a `where` clause that may hold but that nothing at
  the call shows. One that is known to be false is `violatedConstraint`, and
  the compiler tells the two apart. A pointer whose origin does not convert
  gives the same message, for the initializer of the pointer (#1822).
- `failedEvaluation` covers every way in which code fails when it runs at
  compile time, such as an index out of range. A failed instantiation with
  no note still has no class, so the runner keeps this note with the message,
  as it keeps a constraint's.
- `transferFromConstant` is also the class of `Int^`, since a type is known at
  compile time as a constant is.

## Messages of older classes

| Class | The compiler's message |
|---|---|
| `violatedConstraint` | function instantiation failed: constraint failed: M, for any M |
| `valueAsType` | cannot use a dynamic value in X, for any place X |
| `raisingCall` | cannot call raising function in X |
| `arityMismatch` | 'P' has no free parameters; 'P' refers to an unbound parameter; cannot use parametric function as a runtime closure |
| `typeMismatch` | cannot implicitly convert 'T' to a `StringSpan`, the message of a `comptime assert` |
| `missingExplicitDestruction` | 'x' abandoned without being explicitly destroyed: M, for any M, since a struct may state its own |
| `unknownVariable` | cannot access instance field 'x' without an instance of 'P' |
| `noMain` | 'main()' does not accept parameters |

A failed `comptime assert` gives the text that the program writes, and the
library states its own conditions the same way, so the first pattern takes any
text. It comes after the patterns of the library's messages that have another
class, such as an index out of range.

`valueAsType` already covered a variable in a type or in brackets. The other
places where only a constant may stand give the same words.

A `comptime` member with no value, a `comptime assert` outside a function and
`comptime while` are errors of syntax, which have no class.
