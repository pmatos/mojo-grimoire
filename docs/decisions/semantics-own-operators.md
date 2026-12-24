# Current decisions: every operator on a program's own structs

This page continues [semantics-operators.md](semantics-operators.md), which has
the calls that an operator makes and the order of their errors. The rule here
is the one that the probes of
[own-operators](../../tests/sweep/own-operators/README.md) gave (#2047), and
that page has the evidence.
[semantics-own-methods.md](semantics-own-methods.md) has calls, subscripts,
attributes and conversions.

- **Every operator works alike.** `@` has `__matmul__`, `__rmatmul__` and
  `__imatmul__`, and no built-in type has it. `**` takes a third parameter
  with a default.
- **Overloads.** The method of a binary operator, of `is` and of `op=` may have
  overloads or a type parameter. The forward method is resolved first, by the
  rule of any call. When it is missing, or none of its overloads fits, or
  several fit equally well, the reflected one is resolved. When that has no
  single winner either, the error is the forward one's: `missingMethod`,
  `typeMismatch` (one method), `noMatchingMethod` or `ambiguousCall`
  (several). `TyEnv.operatorTarget` picks, and `chooseBinary` decides the
  direction.
- **Conversions.** The operand that is not the receiver converts as an argument
  does: to an optional value, by an `@implicit` initializer, or as a literal.
  The receiver never does. Both operands are evaluated before a conversion
  runs (`TyEnv.waits`).
- **`is` and `is not`** call `__is__` and `__isnot__`. They have no reflected
  form, and neither gives the other unless the struct declares
  `Identifiable`, which requires `__is__` and supplies `__isnot__`.
- **In place.** `a op= b` is `a.__iop__(b)` and nothing else (`inPlaceCall`).
- **Traits.** `Boolable`, `Intable`, `Floatable`, their `Raising` forms,
  `SizedRaising` and `Identifiable` require their method as `Sized` does
  (`preludeRequirement`). In a trait's own default method an operator is a
  call on the value, since the trait's name is no struct (`operatorCall`).
- **Comparison traits.** The declaration that has the trait's signature is the
  one that the trait calls, also when it is one of several overloads
  (`comparisonNames`).

- **Parameters in brackets.** A method with parameters of its own may be one of
  several overloads. In a program with compile-time code the pass makes the
  choice, since it copies the bodies (`operatorStep`), and there an operator
  becomes the call of the instance. In any other program `chooseBinary` makes
  it, as for methods without parameters.
- **`mut` parameters.** One takes the operand's own place. A variable of another
  type does not fit it, even where its value would convert, so the reflected
  method is tried and the error is `typeMismatch` (`TyEnv.wrongReference`). An
  operand that may not change is `immutablePlace` whatever its type.

Left for later: `where` on an operator's method and a static method with an
operator's name.
