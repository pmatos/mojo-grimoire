# Current decisions: conformance, classes of error of type names

This page continues [conformance-classes.md](conformance-classes.md) with
the classes of a type whose name is no type of the program: one that a
variable hides, and one that names no declaration.

## Types that a variable hides

Within its scope, a variable or a parameter hides a type of its name in a
type too, as in a call. The compiler gives "cannot use a dynamic value in
type specification" for a whole type, and "cannot use a dynamic value in
a parameter list" for a type inside `List[...]` or `Array[...]`, at any
depth. The name is `Int`, `Bool`, a struct of the program, or any other
name used as a type. It is hidden in a variable's annotation, with an
initializer or not, a parameter's type, a result, `-> ref[a] T` included,
and `List[T]()` and `List[T](...)` wherever they stand. A parameter hides
the types of the parameters after it, the result and the body, not an
earlier parameter's type or its own; a variable, also bound with `ref`,
uninitialized or moved out, hides from after its declaration to the end
of its block, not in its own type. A field hides nothing, and a literal's
type, which the program does not write, is not hidden. `diagnostics.json`
maps both messages, matched whole, to `valueAsType`, and the model reports
it: the parser marks each hidden name before `Self` is resolved and
before inference (`MojoGrimoire.Parse.HiddenTypes`). A call of the
variable stays `missingMethod`. The human ruled this on 2026-11-20 (#193).

The model reports the error in program order: after an earlier error in
the body, and before the declaration's initializer, its reuse of a name
and the arguments of `List[T](...)`, as the compiler does. Among the
declarations, it takes its place in the type phase's order
([semantics-error-order-types.md](semantics-error-order-types.md#the-order-of-the-type-phase)).
A function's or a method's signature is resolved where a body first
refers to it, and a struct's `__init__` signature with the struct, in
declaration order, as the compiler does
([the order](semantics-error-order-types.md#resolving-a-signature-where-a-body-first-uses-it),
#231). And
`ref r = List[T]()` stays `notAReference`, while `List[T]()` passed to a
`mut` parameter is `valueAsType` of the name it hides, before the
temporary's mutability, as the compiler reports it (#367); any other
temporary passed `mut` is `immutablePlace` (#81).

A variable named `List` or `Array` makes `List[...]` a subscript of the
variable, which the compiler reports with other errors. The model does
not mark those names, and keeps its result on `main` until #232 is ruled.

Rejected: `invalidType`, which maps no compiler message, and treating the
programs as outside the subset, exit 3, which would hide a real
disagreement, since the compiler rejects them.

## Types that name no declaration

A type that names a struct the program does not declare is the compiler's
"use of unknown declaration 'Nope'", which `diagnostics.json` maps to
`unknownVariable`. The name stands itself or as the element type of a
list or an array, at any depth, in a variable's annotation, with an
initializer or not, a parameter's type, a result, a struct's field, and
the element type of `List[…]`, with arguments or not. The model reports
`unknownVariable` of the name (`unknownTyName`), before the declaration's
initializer and a name declared twice, as the compiler does, and after the
`valueAsType` of a name that a variable hides (#237). Inside an empty
literal passed `mut`, `List[Nope]()`, it comes before the temporary's
mutability too (#367). The suite's `rejected/unknown_type_*` programs pin
it.

A name of a function of the program stands for a value, not a type: the
compiler reports "expected a type, not a value", which no pattern classes,
and the model reports `unknownVariable` there until a ruling gives it a
class.

Rejected: `invalidType`, which maps no compiler message, and treating the
programs as outside the subset, exit 3, which would hide a real
disagreement, since the compiler rejects them.
