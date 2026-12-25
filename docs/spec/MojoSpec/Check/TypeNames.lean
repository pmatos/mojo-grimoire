import VersoManual
import MojoGrimoire.Check.TypeNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Names in type annotations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.archetypeName
*Definition: the name of an archetype.* The type that stands for a type
parameter of a generic function is named after the parameter and the function, or
the struct and the method. So two functions' parameters of one name stay apart, as
do those of the copies of a function with `*xs`.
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

:::readable MojoGrimoire.Check.missingMember
*A member of an error.* A member that a value lacks is `missingMethod` or
`unknownAttribute` as the type says. An `Error` has no fields.
:::

:::readable MojoGrimoire.Check.badParamOrder MojoGrimoire.Check.badOrderInParams
*Rule: parameter order.* An unnamed parameter following a named one, or one
that is not positional-only, makes the annotation invalid. Each function type has its own list,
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

:::readable MojoGrimoire.Check.needlessBrackets
*Rule: brackets on what takes none.* A type or a function without parameters
that is given one where a type stands, as in `Int[0]`, is `arityMismatch`,
whatever is in the brackets. A trait is `notAList`.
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
of nothing is `unknownVariable` in both, and a member of a type has errors of its own (`memberTypeError?`). Brackets after a type or a function that has
no parameters are `arityMismatch`, whatever they hold, and after `None` or a trait
`notAList`. For example, with `trait K`,
`var x: K` is fine and `var xs: List[K] = []` is `typeMismatch`; with a
function `def f() -> Int`, `var x: f` is `valueAsType` and `List[f]` is
`typeMismatch`.
:::

:::readable MojoGrimoire.Check.memberTypeError?
*Rule: a member of a type in the place of a type.* In `x: S.k`, where `S` names a type, a
trait or a function and `k` is no type that `S` holds, `k` is an attribute that `S` lacks,
`unknownAttribute`. A field of the struct `S` needs a value of it, and is `unknownVariable`. A method of it,
also `__init__`, `__deinit__` and `copy`, is a value: `valueAsType`, or `typeMismatch` as an
argument in brackets, and `ambiguousCall` when it is overloaded. The types of the library
follow the same rule, in a section of its own.
:::

:::readable MojoGrimoire.Check.originNameError
*Rule: the error of a name in an origin.* A name in `ref [o] T` that is no parameter of the function
is `unknownVariable` when nothing has it; a field or a method of the struct around
it is no such name without `self.`. An overloaded function is `ambiguousCall`. A type,
a trait, a constant, a parameter in brackets, `True`, `None` and a function declared once are
known, but have no place in memory: `escapingReference`. So is any expression that is no
place, but for a name in it that nothing has.
:::

:::readable MojoGrimoire.Check.abiError
*Definition: conventions that do not exist.* The text of an `abi` is converted
to `CallingConvention`. One that names no conventions does not convert, which
is `typeMismatch`. A convention may also be named as a member, `abi(.c)`, and one
that `CallingConvention` does not have is `unknownAttribute`.
:::

:::readable MojoGrimoire.Check.annotationErrorIn MojoGrimoire.Check.paramNameError MojoGrimoire.Check.annotationError MojoGrimoire.Check.argumentError
*Rule: order of name resolution.* Resolve names from left to right,
including inside lists and arrays, whose element types are type
arguments. Each function type introduces its own
parameter names. Resolve each parameter's type before checking its name
for repetition, then resolve the result. An earlier unknown type or
duplicate takes precedence over a later use of a value as a type.
An `abi` that names no conventions comes before every name of its function
type.
An argument of `Tuple` that is `None`, a literal or a trait is
`typeArgumentMismatch`. A tuple of types `(A, B)` is `valueAsType` where a
type is expected, and `noMatchingInit` as a type argument.
A generic type takes as many arguments as it has parameters: `List[]`, `List[A, B]` and
`Array[A]` are `arityMismatch`. One argument more for `Dict`, `Set` or `Counter` says how keys are hashed,
and a type does not, so that is `typeArgumentMismatch`. The names of the arguments are resolved
before they are counted, and their kinds after that.
The type of the elements of a view is resolved as that of a list.
`Span` and `Pointer` take a type and an origin, and any other number of
arguments is `arityMismatch`.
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
MojoGrimoire.Check.abiError 15250179365022808785

MojoGrimoire.Check.errorTy 4380553953132922035

MojoGrimoire.Check.missingMember 3017233949430375100

MojoGrimoire.Check.findStruct 1725835716365730782


MojoGrimoire.Check.hiddenTypeError 14390621729370783018

MojoGrimoire.Check.annotationError 13555489094995978562

MojoGrimoire.Check.paramNameError 4585491403372800841

MojoGrimoire.Check.badParamOrder 5353927709105295613

MojoGrimoire.Check.badOrderInParams 2452938093047342457

MojoGrimoire.Check.typeNameError 12858279880125092598

MojoGrimoire.Check.repeatedParam 6314885133095317404

MojoGrimoire.Check.typeError 9931197800123927204

MojoGrimoire.Check.dataStruct 3979353048950635737

MojoGrimoire.Check.indexInvalidType 15802102634424194906

MojoGrimoire.Check.isIndexInvalid 12347953731298580096

MojoGrimoire.Check.indexMissing 1132771641208717847

MojoGrimoire.Check.indexNoMatch 5826600296834221660

MojoGrimoire.Check.indexCall 4792847060540609736

MojoGrimoire.Check.indexCallError 10361738308430586978

MojoGrimoire.Check.indexErrorType 12798641663839369108

MojoGrimoire.Check.NameKind 3304755488147807431

MojoGrimoire.Check.nameKind 15436208175870246359

MojoGrimoire.Check.isTraitName 9181478578262409264

MojoGrimoire.Check.isTraitTy 13552270037642767101

MojoGrimoire.Check.typeArgumentMismatch 15930603433044332806

MojoGrimoire.Check.nameError 8396129363489182329

MojoGrimoire.Check.annotationErrorIn 2948595048822418330

MojoGrimoire.Check.argumentError 3138904413754854658

MojoGrimoire.Check.calleeStruct 13830329785833644662

MojoGrimoire.Check.archetypeName 15880518158240584641

MojoGrimoire.Check.needlessBrackets 8103666270221250231

MojoGrimoire.Check.memberTypeError? 5728599356088448086

MojoGrimoire.Check.originNameError 5317295571732764940
```
