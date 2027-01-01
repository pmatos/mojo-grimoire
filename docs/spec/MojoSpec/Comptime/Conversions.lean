import VersoManual
import MojoGrimoire.Comptime.Conversions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Initializers for conversions: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.convertedName MojoGrimoire.Comptime.convertedValue MojoGrimoire.Comptime.convertBy
*Rule: conversion by an initializer with brackets.* A value of the type `T` converts to the struct
`S` as the call `S(x)` would with a variable `x` of the type `T`, if only the `@implicit`
initializers with parameters in brackets took part: the value tells the parameters, their
default values and the `where` clause count, and a tie converts nothing. An initializer that takes a
`StringLiteral` or an `IntLiteral` converts the literal itself, and nothing else. A function converts by its own
name, and a variable that holds one does not.
:::

:::readable MojoGrimoire.Comptime.settleConversions MojoGrimoire.Comptime.settleConversionsOf
*Definition: the initializers that conversions need.* Each type that is converted has an
initializer of its own. Its body may convert other values, which need more of them, until nothing
is left to add. A constant that is computed at compile time needs those of its expression first.
:::

:::readable MojoGrimoire.Comptime.evaluatedAt
*Rule: a text known at compile time.* Where a `StaticString` is expected, a constant of the type `String` converts to one.
:::

```pins
MojoGrimoire.Comptime.convertedName 13205368927893442627

MojoGrimoire.Comptime.convertBy 10010021896047854482

MojoGrimoire.Comptime.settleConversions 1720719172653145797

MojoGrimoire.Comptime.settleConversionsOf 5955695029079183450

MojoGrimoire.Comptime.convertedValue 9016196423798666097

MojoGrimoire.Comptime.evaluatedAt 11937487386567613271
```
