import VersoManual
import MojoGrimoire.Core.Number
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Number types" =>

:::moduleDocs
:::

A number type is one of the scalar integer types or `Scalar[DType.bool]`,
the scalar whose values are true and false. That scalar is not `Bool`, and
neither type is given where the other is expected, but a `Bool` converts to
the scalar. Every value of a number type is one number, a `SIMD` vector of
one lane.

:::readable MojoGrimoire.Core.NumTy MojoGrimoire.Core.NumTy.name MojoGrimoire.Core.NumTy.ofName? MojoGrimoire.Core.NumTy.ofPrelude? MojoGrimoire.Core.NumTy.ofDType? MojoGrimoire.Core.NumTy.simdName
*Definition: number types.* An integer type is written with its name, or
with its `DType` field as `Scalar[DType.int8]` or `SIMD[DType.int8, 1]`.
`Byte` is another name of `UInt8`, unless the program declares a struct
of that name. The scalar of `DType.bool` has only the two longer
spellings.
:::

:::readable MojoGrimoire.Core.NumTy.key MojoGrimoire.Core.NumTy.ofKey?
*Definition: keys of number types.* A key stands for a number type inside
the name of an operation that belongs to it. Two types never share one.
:::

:::readable MojoGrimoire.Core.Number MojoGrimoire.Core.Number.ty MojoGrimoire.Core.Number.ofInt MojoGrimoire.Core.Number.toInt MojoGrimoire.Core.Number.cast (pin := MojoGrimoire.Core.ScalarInt.ofInt)
*Definition: conversion between number types.* A number converts through
its mathematical value, where true is $`1` and false is $`0`. An integer
type keeps the value modulo $`2^w`, with $`w` its width. The boolean scalar
is true for any value but $`0`. An integer literal converts in the same
way: `Int8(200)` is $`-56` and `Scalar[DType.bool](2)` is true.
:::

:::readable MojoGrimoire.Core.Number.truth MojoGrimoire.Core.Number.show
*Definition: truth and text.* A number is true when it is not zero. An
integer is written in decimal, with a `-` before a negative value, and the
boolean scalar as `True` or `False`.
:::

:::readable MojoGrimoire.Core.IntDivision MojoGrimoire.Core.IntDivision.settled (pin := MojoGrimoire.Core.IntKind.width) (pin := MojoGrimoire.Core.IntKind.signed)
*Definition: divisions with one result.* Three operators divide integers.
`//` rounds the quotient down, `%` gives the remainder of that division, and
`/` rounds the quotient toward zero and keeps the type of its operands.

Dividing the least value of a signed type by $`-1` gives a quotient that the
type cannot hold. Its wrapped value is the least value again, with remainder
$`0`. When the program computes such a division as it runs, only some widths
have that one result: `//` at every width but 64 bits, and `%` above 64 bits.
At the other widths, and for `/` at any width, evaluating the division is
outside the subset. So is `/` with a zero divisor, while `//` and `%` by zero
give $`0`.
:::

```pins
MojoGrimoire.Core.NumTy 4072782739046156335

MojoGrimoire.Core.NumTy.name 5026518861627861753

MojoGrimoire.Core.NumTy.ofName? 7978467179360336389

MojoGrimoire.Core.NumTy.ofPrelude? 14842026555684484909

MojoGrimoire.Core.NumTy.ofDType? 11610596732582417409

MojoGrimoire.Core.NumTy.simdName 312788382789593792

MojoGrimoire.Core.NumTy.key 17642391371093065662

MojoGrimoire.Core.NumTy.ofKey? 3601425652912026433

MojoGrimoire.Core.Number 6869417406613887267

MojoGrimoire.Core.Number.ty 9625401673655215555

MojoGrimoire.Core.Number.ofInt 6157384724372863235

MojoGrimoire.Core.Number.toInt 3796373561697872836

MojoGrimoire.Core.Number.cast 4225635652267943268

MojoGrimoire.Core.ScalarInt.ofInt 3646812168337981020

MojoGrimoire.Core.Number.truth 578176356036145617

MojoGrimoire.Core.Number.show 3872766810277698182

MojoGrimoire.Core.IntDivision 4850715357633576328

MojoGrimoire.Core.IntDivision.settled 732331977868663947

MojoGrimoire.Core.IntKind.width 4760916758207829325

MojoGrimoire.Core.IntKind.signed 2246795159117466663
```
