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
converts to a number by its `__int__`, and one that conforms to `Boolable`
to a $`\mathsf{Bool}` by its `__bool__`. The method alone, with no
conformance, does not suffice.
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

:::readable MojoGrimoire.Parse.TyEnv.conversion MojoGrimoire.Parse.elementsConversion (pin := MojoGrimoire.Parse.numberCallee?)
*Definition: calls that convert.* A tuple has its own `len`, and `Tuple(…)` its
own rule (`tupleConversion`). With no argument, a number type gives
zero and $`\mathsf{Bool}` gives $`\mathsf{False}`. A call that is an
operation on vectors comes first (`vectorConversion`). `Bool(e)` is the truth
value of a number, a String or a list. Text converts to and from
$`\mathsf{Int}` by the operations on Strings, and to `Float64` as `atof` reads it.
`Optional(x)` holds $`x`. `hash(x)` has its own rule (`hashConversion`), and so
have the functions of the prelude, such as `min` (`TyEnv.functionCall`) and `ord` (`textFunction`).
`Span(x)` is a view of the elements of $`x`, and `List(x)` a list of copies
of them, where $`x` is a list, an array, a view, a range or an optional value,
which has one element or none. Other iterables give theirs to a loop
(`TyEnv.gathers`), and any other $`x` is `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.listed
*Definition: what a list is made of.* An optional value stands for the value
that it holds, if any, and every other $`x` for itself.
:::

:::readable MojoGrimoire.Parse.TyEnv.typeMember MojoGrimoire.Parse.writtenLength (pin := MojoGrimoire.Parse.numberBound)
*Definition: bounds.* `T.MAX` and the other bounds are constants of the type
$`T`. Read through a variable that is a number, `x.MAX` is the bound of the
variable's type. A type of vectors has the bound of its lanes in every lane, and
`v.length` is the number of lanes. `Array[T, n].length` is $`n`.
The constants of `String` are read in the same way
(`TyEnv.textMember`).
:::

```pins
MojoGrimoire.Parse.structConversion 12851523359475306993

MojoGrimoire.Parse.TyEnv.numberConversion 5987823949663376497

MojoGrimoire.Core.Number.ofInt 17370661741731741587

MojoGrimoire.Parse.TyEnv.conversion 9102602859006493974

MojoGrimoire.Parse.numberCallee? 5260731170323982707

MojoGrimoire.Parse.TyEnv.typeMember 8253460035817172657

MojoGrimoire.Parse.writtenLength 6010075089592506747

MojoGrimoire.Parse.numberBound 2317873488837550321

MojoGrimoire.Parse.elementsConversion 5424949523276017007

MojoGrimoire.Parse.listed 14006080194925017334
```
