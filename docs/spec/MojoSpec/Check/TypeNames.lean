import VersoManual
import MojoGrimoire.Check.TypeNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Names in type annotations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.errorTy MojoGrimoire.Check.findStruct
*Struct names.* A struct name selects the first struct in the program
declared with that name. In the absence of a declaration, `Error`
names the built-in error type. A handler receives that built-in type
even when a declaration hides its name.
:::

:::readable MojoGrimoire.Check.unknownTyName MojoGrimoire.Check.unknownParamsName
*Definition: types that name no declaration.* A type names no declaration
when a struct name in it names no struct the program declares, itself or
through its lists, arrays and the parameters and result of its function
types, at any depth. A variable that hides a
name in a type gives its own error first (`hiddenTypeError`).
:::

:::readable MojoGrimoire.Check.badParamOrder MojoGrimoire.Check.badOrderInParams
*Rule: parameter order.* An unnamed parameter following a named one
makes the annotation invalid. Each function type has its own list,
including a function type in a parameter, result, list or array.
:::

:::readable MojoGrimoire.Check.hiddenTypeError MojoGrimoire.Check.typeNameError
*Definition: the error of a name in a type.* A violation of parameter
order gives `invalidType` before names are resolved. A variable used as a type
is `valueAsType`. Brackets on a variable named `List` or `Array` are
a subscript. Its error is the error of the type at this position.
A type as an index of an `Int` is `typeMismatch`, and two arguments
to its getter are `arityMismatch`. A list or array has no matching
getter for a type argument. A value with no subscript is `notAList`,
and one with a setter alone lacks the getter. A subscript yielding
an `Int` used as a callee lacks `__call__`. A name of a struct the
program does not declare is `unknownVariable`. Any other type has
no such error.
:::

:::readable MojoGrimoire.Check.repeatedParam MojoGrimoire.Check.repeatedInTy MojoGrimoire.Check.repeatedInParams
*Definition: repeated parameter names.* Each function type introduces
its own parameter names. A name can occur only once in that list, even
in a function type inside a list, array, parameter or result. Unnamed
parameters bind no names.
:::

:::readable MojoGrimoire.Check.typeError
*Definition: the error of a type.* A parameter, a result or a variable
declared with a type that no value may have is rejected with
the error of its parameter order or names if it has one (`typeNameError`),
with `duplicate` for a repeated
parameter name in a function type, and with `invalidType` otherwise.
:::

```pins
MojoGrimoire.Check.errorTy 15367958385890727234

MojoGrimoire.Check.findStruct 869460393663890139

MojoGrimoire.Check.unknownTyName 15329141624540745921

MojoGrimoire.Check.unknownParamsName 7843687378210660410

MojoGrimoire.Check.hiddenTypeError 6453157285409365078

MojoGrimoire.Check.badParamOrder 1865687835159293651

MojoGrimoire.Check.badOrderInParams 1276016758679812390

MojoGrimoire.Check.typeNameError 8030084256669021622

MojoGrimoire.Check.repeatedParam 3225993326253284542

MojoGrimoire.Check.repeatedInTy 11711721394291361274

MojoGrimoire.Check.repeatedInParams 15034752496282651452

MojoGrimoire.Check.typeError 11450242547666230517
```
