# Current decisions: conformance, unknown names and attributes

This page continues [the error classes](conformance-classes.md) with
the diagnostics for an undeclared name and for a missing member.
For names in types, see [type names](conformance-classes-types.md).

## Calls of undeclared names

The pin reports "use of unknown declaration 'nope'" both for a read of
`nope` and for a call `nope()`. The model reports `unknownVariable` for
both (#126), with or without a declared type for the result. The suite
uses the same pattern for each. The built-in `len` and `print` have their
own rules when the program declares neither a function nor a struct of
that name and no variable hides it.

## Unknown fields and methods

The compiler gives one error, "'T' value has no attribute 'a'", for a field
and for a method that the type `T` lacks, whatever `T` is. The model
reports both as one class, `unknownAttribute`, and the suite compares it
exactly, as every other class (#42).

Keeping `unknownField` and `unknownMethod` and letting the suite accept
either would allow a program to agree even when the model rejects it
for the other reason. Giving both classes one name in the driver would
leave the checker and suite reporting different classes, and the Lean
tests would pin a distinction the compiler does not make. The project
rejected both alternatives.

## Names of types as values

"dynamic type values not permitted yet; try creating a 'comptime' instead of a
'var'" and "cannot use package name 'm' as a runtime value" are one class,
`typeAsValue` (#1597): both say that no variable can hold what the name stands
for. The other uses of such a name need no class of their own, since the
compiler checks them as uses of a value of any other type
([names](semantics-names.md)). "cannot implicitly convert 'T' type as a value to
an instance of 'T'", "cannot convert function to non-function type 'T'" and
"no 'f' candidates have type 'T'" are type mismatches, and "types are not
subscriptable" is `notAList`.
