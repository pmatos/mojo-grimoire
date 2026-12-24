import VersoManual
import MojoGrimoire.Parse.Conversion
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Conversions" =>

:::moduleDocs
:::

A call of a type with one value converts the value to that type.

:::readable MojoGrimoire.Parse.structConversion
*Definition: conversion of a struct.* A struct that conforms to `Intable`
converts to a number by its `__int__`, one that conforms to `Floatable` to a
`Float64` by its `__float__`, and one that conforms to `Boolable` to a
$`\mathsf{Bool}` by its `__bool__`. The traits `IntableRaising` and
`FloatableRaising` are for methods that may raise. The method alone, with no
conformance, does not suffice: no initializer of `Bool` fits, `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.TyEnv.numberConversion (pin := MojoGrimoire.Core.Number.ofInt)
*Definition: conversion to a number type.* `T(e)` of an integer literal is
the literal's value as a `T`. A floating-point literal converts so to a
floating-point type, and is `violatedConstraint` for any other. Of a number or a $`\mathsf{Bool}` it is the
converted number. Of a struct it converts what `__int__` returns, to an
integer type or the boolean scalar.
A list literal of one element converts as that element does.
Any other value has no conversion, and the program is rejected.
:::

:::readable MojoGrimoire.Parse.TyEnv.errorOfValues
*Rule: an error of values.* `Error(a, b)` has the text of `String(a, b)`, and
writes its arguments as often as that does.
:::

:::readable MojoGrimoire.Parse.TyEnv.conversion MojoGrimoire.Parse.elementsConversion (pin := MojoGrimoire.Parse.numberCallee?)
*Definition: calls that convert.* A tuple has its own `len`, and `Tuple(…)` its
own rule (`tupleConversion`). With no argument, a number type gives
zero and $`\mathsf{Bool}` gives $`\mathsf{False}`. A call that is an
operation on vectors comes first (`vectorConversion`). `Bool(e)` is the truth
value of a number, a String or a list. Text converts to and from
$`\mathsf{Int}` by the operations on Strings, and to `Float64` as `atof` reads it.
`String` and `Error` take a text for C as the text it holds (`writtenForeign`).
`Optional(x)` and `Atomic(x)` hold $`x`, and `ArcPointer(x)` and `OwnedPointer(x)` own it. `NoneType()` is a value of the type of `None`. `hash(x)` has its own rule (`hashConversion`), and so
have the functions of the prelude, such as `min` (`TyEnv.functionCall`) and `ord` (`textFunction`).
`Span(x)` is a view of the elements of $`x`, and `List(x)` a list of copies
of them. `repr(xs)` names the type of a parameter `*xs`, and `List(xs)` fits no
initializer.
:::

:::readable MojoGrimoire.Parse.TyEnv.typeMember (pin := MojoGrimoire.Parse.numberBound)
*Definition: bounds.* `T.MAX` and the other bounds are constants of the type
$`T`. Read through a variable that is a number, `x.MAX` is the bound of the
variable's type. A type of vectors has the bound of its lanes in every lane, and
`v.length` is the number of lanes. The cases of an `enum` are read in the same
two ways, and so are the constants of `String` (`TyEnv.textMember`).
:::

:::readable MojoGrimoire.Parse.TyEnv.typedSpanOf
*Definition: a view with the type of its elements.* `Span[T](x)` is the view
`Span(x)` when the elements of $`x` have the type $`T`, and the elements of a literal
become values of $`T`. `Span[mut=False, T](x)` and `ImmSpan[T](x)` can only read
them, and `MutSpan[T](x)` needs an $`x` that can change. Any other $`x` is
`noMatchingInit`.
:::

```pins
MojoGrimoire.Parse.structConversion 2391403495569939346

MojoGrimoire.Parse.TyEnv.numberConversion 6122780638823083510

MojoGrimoire.Core.Number.ofInt 17370661741731741587

MojoGrimoire.Parse.TyEnv.conversion 14261384623470138135

MojoGrimoire.Parse.numberCallee? 10889856087594581514

MojoGrimoire.Parse.TyEnv.typeMember 4577291949146284689

MojoGrimoire.Parse.numberBound 2317873488837550321

MojoGrimoire.Parse.elementsConversion 14184066902100918293

MojoGrimoire.Parse.TyEnv.errorOfValues 923725861094762842

MojoGrimoire.Parse.TyEnv.typedSpanOf 4341107232265878647
```
