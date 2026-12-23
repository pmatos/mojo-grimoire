import VersoManual
import MojoGrimoire.Check.TypeNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Names in type annotations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.errorTy MojoGrimoire.Check.findStruct MojoGrimoire.Check.calleeStruct MojoGrimoire.Check.dataStruct
*Struct names.* A struct name selects the first struct in the program
declared with that name. In the absence of a declaration, `Error`
names the built-in error type. A handler receives that built-in type
even when a declaration hides its name.
When a struct has several initializers, each overload name of the struct
selects one of them for a construction. The struct keeps its declared name.
An inferred range type has the fields and copying rules of its own
library declaration. No source type name selects this declaration.
A construction whose arguments have turns sees the parameters of the
initializer, or the fields, in the order of its arguments (`calleeStruct`).
:::

:::readable MojoGrimoire.Check.badParamOrder MojoGrimoire.Check.badOrderInParams
*Rule: parameter order.* An unnamed parameter following a named one
makes the annotation invalid. Each function type has its own list,
including a function type in a parameter, result, list or array.
:::

:::readable MojoGrimoire.Check.indexInvalidType MojoGrimoire.Check.isIndexInvalid
*Order of errors across signatures.* The rule for unnamed parameters
applies to the written signature. A method reached through a subscript
has a signature of its own. Its malformed parameter list gives
`invalidType` for the offending type when the subscript reaches that
method. An unknown name earlier in the enclosing signature still
takes precedence.
:::

:::readable MojoGrimoire.Check.NameKind MojoGrimoire.Check.nameKind MojoGrimoire.Check.isTraitName MojoGrimoire.Check.isTraitTy
*Definition: what a name denotes.* A name written where a type is
expected denotes one of eight kinds of thing: a type that values may
have, a trait, a generic type whose parameters are not bound, a value
known at compile time that is no function, a function declared once, an
overloaded function, a value known only when the program runs, or
nothing. A declaration of the program comes before one of the prelude's:
a struct is a type and a trait a trait, and a function declared twice is
overloaded. The prelude's names have the kinds its tables give
(`preludeTypes` and the tables beside it). A variable of that name hides
the declaration, as for any type.
:::

:::readable MojoGrimoire.Check.typeArgumentMismatch MojoGrimoire.Check.nameError
*Rule: the error of a name by its place.* The places where a type is
written come in two families, and only the family decides the error. In
a *type place*, a variable's, a parameter's or a field's type, a result,
a function type's parameter or result, a type or a trait is fine, a value
or a function is `valueAsType`, an overloaded function `ambiguousCall`,
and a generic type without its parameters `invalidType`. A *type
argument*, the element type of a list or an array, must be a type: any
other compile-time value there, a trait, a function or a literal among
them, is `typeMismatch`, since the argument is a value of the wrong type
for a parameter whose type is `AnyType`. A variable, or a value known
only when the program runs, is `valueAsType` in either place, since an
argument must be known at compile time before its type is asked. A name
of nothing is `unknownVariable` in both. For example, with `trait K`,
`var x: K` is fine and `var xs: List[K] = []` is `typeMismatch`; with a
function `def f() -> Int`, `var x: f` is `valueAsType` and `List[f]` is
`typeMismatch`.
:::

:::readable MojoGrimoire.Check.annotationErrorIn MojoGrimoire.Check.paramNameError MojoGrimoire.Check.annotationError MojoGrimoire.Check.argumentError
*Rule: order of name resolution.* Resolve names from left to right,
including inside lists and arrays, whose element types are type
arguments. Each function type introduces its own
parameter names. Resolve each parameter's type before checking its name
for repetition, then resolve the result. An earlier unknown type or
duplicate takes precedence over a later use of a value as a type.
An argument of `Tuple` that is `None`, a literal or a trait is
`typeArgumentMismatch`. A tuple of types `(A, B)` is `valueAsType` where a
type is expected, and `noMatchingInit` as a type argument.
`Optional` takes exactly one type, and any other number is `arityMismatch`.
The type of the elements of a view is resolved as that of a list.
:::

:::readable MojoGrimoire.Check.hiddenTypeError MojoGrimoire.Check.typeNameError MojoGrimoire.Check.indexMissing MojoGrimoire.Check.indexNoMatch MojoGrimoire.Check.indexCall MojoGrimoire.Check.indexCallError MojoGrimoire.Check.indexErrorType
*Definition: the error of a name in a type.* Incorrect parameter order
gives `invalidType` before names are resolved. A variable used as a type
is `valueAsType`. Brackets on a variable named `List` or `Array` are
a subscript. Its error is the error of the type at this position.
For example, the sum in `List[True + 1]` fails because a Boolean
lacks `__add__`. The same sum with the operands reversed has no
matching method for the integer literal. A failed call within the
subscript retains its error, including the name for an invalid
declaration, convention or origin, the missing conformance for
`traitConformance`, the argument counts for `arityMismatch` and the
unwritable operand for `immutablePlace`.
A successful subscript in a type position gives `valueAsType`, even
inside a further subscript.
A type as an index of an `Int` is `typeMismatch`, and two arguments
to its getter are `arityMismatch`. An integer index of a String is
`ambiguousStringIndex`, and any other index of a String has no
matching getter. A list or array has no matching
getter for a type argument. A value with no subscript is `notAList`,
and one with a setter alone lacks the getter. A subscript yielding
an `Int` used as a callee lacks `__call__`. Any other name has the error
of its kind and place (`nameError`). A repeated parameter name gives `duplicate`.
:::

:::readable MojoGrimoire.Check.repeatedParam
*Definition: repeated parameter names.* Each function type introduces
its own parameter names. A name can occur only once in that list, even
in a function type inside a list, array, parameter or result. Unnamed
parameters bind no names.
:::

:::readable MojoGrimoire.Check.typeError
*Definition: the error of a type.* A parameter, a result or a variable
declared with a type that no value may have is rejected with
the error of its parameter order or the first error of its names (`typeNameError`), including `duplicate`
for a repeated parameter, and with `invalidType` otherwise.
:::

```pins
MojoGrimoire.Check.errorTy 15367958385890727234

MojoGrimoire.Check.findStruct 5308139813708983450

MojoGrimoire.Check.hiddenTypeError 12641879649255952509

MojoGrimoire.Check.annotationError 17931608420998386750

MojoGrimoire.Check.paramNameError 10246891199645455620

MojoGrimoire.Check.badParamOrder 17297460305235833843

MojoGrimoire.Check.badOrderInParams 1276016758679812390

MojoGrimoire.Check.typeNameError 17412471109579406270

MojoGrimoire.Check.repeatedParam 3225993326253284542

MojoGrimoire.Check.typeError 3851967465479419414

MojoGrimoire.Check.dataStruct 12692072368888318572

MojoGrimoire.Check.indexInvalidType 2693912164791479362

MojoGrimoire.Check.isIndexInvalid 2146698668021203842

MojoGrimoire.Check.indexMissing 8750521261587471515

MojoGrimoire.Check.indexNoMatch 13820024969942060965

MojoGrimoire.Check.indexCall 7653225048271249266

MojoGrimoire.Check.indexCallError 13887251572418461505

MojoGrimoire.Check.indexErrorType 11029581155341730998

MojoGrimoire.Check.NameKind 3304755488147807431

MojoGrimoire.Check.nameKind 9427224751735439767

MojoGrimoire.Check.isTraitName 11392165283664824500

MojoGrimoire.Check.isTraitTy 13090644843173757834

MojoGrimoire.Check.typeArgumentMismatch 15764309048563472297

MojoGrimoire.Check.nameError 6492162706011450068

MojoGrimoire.Check.annotationErrorIn 9204602385661708397

MojoGrimoire.Check.argumentError 10242085538546162031

MojoGrimoire.Check.calleeStruct 13159760009536167469
```
