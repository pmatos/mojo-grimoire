import VersoManual
import MojoGrimoire.Check.TypeNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Names in type annotations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.errorTy MojoGrimoire.Check.findStruct MojoGrimoire.Check.dataStruct
*Struct names.* A struct name selects the first struct in the program
declared with that name. In the absence of a declaration, `Error`
names the built-in error type. A handler receives that built-in type
even when a declaration hides its name.
When a struct offers both a written and a fieldwise initializer, the
second overload name selects the fieldwise one for that construction.
The struct keeps its declared name.
An inferred range type has the fields and copying rules of its own
library declaration. No source type name selects this declaration.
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

:::readable MojoGrimoire.Check.annotationError MojoGrimoire.Check.paramNameError
*Rule: order of name resolution.* Resolve names from left to right,
including inside lists and arrays. Each function type introduces its own
parameter names. Resolve each parameter's type before checking its name
for repetition, then resolve the result. An earlier unknown type or
duplicate takes precedence over a later use of a value as a type.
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
an `Int` used as a callee lacks `__call__`. A name of a struct the
program does not declare is `unknownVariable`. A repeated parameter name gives `duplicate`.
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

MojoGrimoire.Check.findStruct 2093697652801618961

MojoGrimoire.Check.hiddenTypeError 12641879649255952509

MojoGrimoire.Check.annotationError 9200027125947198433

MojoGrimoire.Check.paramNameError 9240895051848282162

MojoGrimoire.Check.badParamOrder 4452633578394090129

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

MojoGrimoire.Check.indexCallError 4603405835060040812

MojoGrimoire.Check.indexErrorType 18241325049852493347
```
