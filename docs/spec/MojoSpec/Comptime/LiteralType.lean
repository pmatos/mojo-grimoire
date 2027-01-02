import VersoManual
import MojoGrimoire.Comptime.LiteralType
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types with one value: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.literalText? MojoGrimoire.Comptime.literalTypes MojoGrimoire.Comptime.literalType? MojoGrimoire.Comptime.functionType MojoGrimoire.Comptime.typedFunction? MojoGrimoire.Comptime.isFunctionType MojoGrimoire.Comptime.isLiteralType MojoGrimoire.Comptime.literalOf? MojoGrimoire.Comptime.isValueOf
*Definition: the type of a literal.* `type_of(3)` is `IntLiteral[3]`, a type
whose one value is `3`; `1 + 2` has it too. `2.5` and `"a"` have such types as
well. The type of a function, of the program or of the library, has that function as its one value:
another function with the same parameters and result is `typeMismatch`.
A string literal, or several joined with `+`, is also a value of `StaticString`,
and no computed string is one.
:::

:::readable MojoGrimoire.Comptime.ordinaryType MojoGrimoire.Comptime.elementType MojoGrimoire.Comptime.storedType MojoGrimoire.Comptime.storedField
*Rule: a literal type in brackets is an ordinary one.* `List[type_of(3)]` is
`List[Int]`, and `f[type_of(3)]()` runs `f[Int]`. A field of a literal type
holds its one value, and assigning it any other is `typeMismatch`. A parameter
or a result of a literal type is outside this semantics, and so is such a field in
a struct that is made from the values of its fields.
:::

:::readable MojoGrimoire.Comptime.typeOfNone MojoGrimoire.Comptime.heldType MojoGrimoire.Comptime.hasTypeOfNone MojoGrimoire.Comptime.Scope.withNone
*Rule: the type of `None`.* `type_of(None)` is not `NoneType`. Of the values, only `None`, and a
variable that it was given to, are of this type: `var x: type_of(None) = NoneType()` is `typeMismatch`. They
convert to `NoneType`. An argument, a result, a field or an element whose type is written as
`type_of(None)` has the type `NoneType`.
:::

:::readable MojoGrimoire.Comptime.unknownType MojoGrimoire.Comptime.asksForType MojoGrimoire.Comptime.madeLiteral
*Rule: constructing.* `type_of(3)()` is `3`. A literal type takes no argument:
`type_of(3)(5)` is `noMatchingInit`. A type that depends on an open
parameter is one of its own, of which only its traits are known.
:::

:::readable MojoGrimoire.Comptime.readFieldTy
*Rule: a value in the place of what a case holds.* A case of a `union` holds a value
of a type that stands for itself, not in brackets. So with `comptime n = 3`, the case
`case a(n)` is `valueAsType`.
:::

```pins
MojoGrimoire.Comptime.typeOfNone 7281167828067327500

MojoGrimoire.Comptime.heldType 17283996098492745644

MojoGrimoire.Comptime.hasTypeOfNone 4610985603728969435

MojoGrimoire.Comptime.Scope.withNone 17026856924125738398

MojoGrimoire.Comptime.elementType 14571341977351113713

MojoGrimoire.Comptime.literalText? 6004532326584160982

MojoGrimoire.Comptime.literalTypes 12551289932713636893

MojoGrimoire.Comptime.literalType? 11900912676243620138

MojoGrimoire.Comptime.functionType 13058201262672855892

MojoGrimoire.Comptime.isLiteralType 4385376675311366034

MojoGrimoire.Comptime.literalOf? 5330473442473040346

MojoGrimoire.Comptime.isValueOf 16788220668262872790

MojoGrimoire.Comptime.ordinaryType 14483926394885413187

MojoGrimoire.Comptime.storedType 6270193579049221301

MojoGrimoire.Comptime.unknownType 10936171459309320455

MojoGrimoire.Comptime.asksForType 4684370237881404331

MojoGrimoire.Comptime.storedField 15311514150774905544

MojoGrimoire.Comptime.madeLiteral 766526189803315223

MojoGrimoire.Comptime.readFieldTy 15471073012157841972

MojoGrimoire.Comptime.isFunctionType 8685806874943101515

MojoGrimoire.Comptime.typedFunction? 5146195029339127278
```
