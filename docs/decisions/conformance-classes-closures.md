# Current decisions: conformance, classes of errors in closures

This page continues [the classes of error](conformance-classes.md) with the
errors of [functions inside functions](semantics-closures.md) (#937). On
2026-12-23 the human left the choice of their names to the implementer. A
message gets a new class only where no older class says the same.

## New classes

| Class | The compiler's message |
|---|---|
| `notCaptured` | Could not infer capture convention of the captured value x; recursive references to nested functions are not supported |
| `invalidCapture` | capture lists expect references to variables; 'f' does not name a capturable value; '^' requires 'var' convention |

- `notCaptured` covers a call of the function itself, because a closure has no
  way to name itself: the name is one that it does not capture.
- `invalidCapture` is an entry that no variable could make right. An entry that
  names nothing at all is `unknownVariable`.

## Messages of older classes

| Class | The compiler's message |
|---|---|
| `unknownVariable` | reference to an unknown value: x |
| `duplicate` | duplicate capture of 'x'; default capture convention was already specified |
| `immutablePlace` | Cannot capture x by mut because it could be immutable; register passible value 'x' can not be captured by 'mut' or by 'ref' |
| `transferFromBorrowed` | Cannot capture x by move because the value is read only |
| `transferFromElement` | cannot consume indirect references to values |
| `invalidType` | lambda is not fully typed; reference to value 'T' with an unspecified type |
| `typeMismatch` | cannot implicitly convert lambda with captures to a thin function; value passed to 'f' cannot be converted from lambda expression to 'F', expected at most 2 compile-time parameters, found 1, or function must declare compile-time parameter 'n'; invalid call to '__call__': parameter 'w' has 'Int' type, but value has type … |
| `valueAsType` | cannot use a capturing lambda in comptime initializer, or in type specification |
| `violatedConstraint` | invalid indirect call: violated constraint |
| `unprovenConstraint` | invalid bindings for parametric value: lacking evidence to prove correctness; invalid indirect call: lacking evidence to prove correctness |

The compiler finds `transferFromElement` later than the rest, after the errors
of types and before the uses of values that are gone, and the model does too.

`read x` in a list was removed from the language and is an error of syntax to
the model, though the compiler has a message for it.
