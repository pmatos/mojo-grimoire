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
the literal's value as a `T`. Of a number or a $`\mathsf{Bool}` it is the
converted number. Of a struct it converts what `__int__` returns.
A list literal of one element converts as that element does.
Any other value has no conversion, and the program is rejected.
:::

:::readable MojoGrimoire.Parse.TyEnv.conversion (pin := MojoGrimoire.Parse.numberCallee?)
*Definition: calls that convert.* With no argument, a number type gives
zero and $`\mathsf{Bool}` gives $`\mathsf{False}`. `Bool(e)` is the truth
value of a number, a String or a list. Text converts to and from
$`\mathsf{Int}` by the operations on Strings.
:::

:::readable MojoGrimoire.Parse.TyEnv.typeMember (pin := MojoGrimoire.Parse.numberBound)
*Definition: bounds.* `T.MAX` and the other bounds are constants of the type
$`T`. Read through a variable that is a number, `x.MAX` is the bound of the
variable's type.
:::

```pins
MojoGrimoire.Parse.structConversion 12141151857295833856

MojoGrimoire.Parse.TyEnv.numberConversion 3560266354182578853

MojoGrimoire.Core.Number.ofInt 6157384724372863235

MojoGrimoire.Parse.TyEnv.conversion 15499888992156500569

MojoGrimoire.Parse.numberCallee? 1582441762930283827

MojoGrimoire.Parse.TyEnv.typeMember 14833079358498250231

MojoGrimoire.Parse.numberBound 5637607138212448892
```
