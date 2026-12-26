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

:::readable MojoGrimoire.Core.NumTy MojoGrimoire.Core.NumTy.name MojoGrimoire.Core.NumTy.ofName? MojoGrimoire.Core.NumTy.ofPrelude? MojoGrimoire.Core.NumTy.ofDType? MojoGrimoire.Core.NumTy.dtypeName MojoGrimoire.Core.NumTy.simdName MojoGrimoire.Core.NumTy.settled MojoGrimoire.Core.NumTy.all MojoGrimoire.Core.NumTy.isInt MojoGrimoire.Core.NumTy.isFloat
*Definition: number types.* A number type is an integer type, a
floating-point type, one of the two special floating-point types or the
boolean scalar. An integer or floating-point type is written with its name,
or with its `DType` field as `Scalar[DType.int8]` or `SIMD[DType.int8, 1]`.
`Byte` is another name of `UInt8`, unless the program declares a struct
of that name. The scalar of `DType.bool` has only the two longer
spellings. A type of C shows the name of the type that it turns into.
:::

:::readable MojoGrimoire.Core.NumTy.key MojoGrimoire.Core.NumTy.ofKey?
*Definition: keys of number types.* A key stands for a number type inside
the name of an operation that belongs to it. Two types never share one.
:::

:::readable MojoGrimoire.Core.Number MojoGrimoire.Core.Number.ty MojoGrimoire.Core.Number.value MojoGrimoire.Core.Number.ofInt MojoGrimoire.Core.Number.toInt? MojoGrimoire.Core.Number.cast? (pin := MojoGrimoire.Core.ScalarInt.ofInt) (pin := MojoGrimoire.Core.ScalarFloat.ofInt) (pin := MojoGrimoire.Core.ScalarFloat.cast) (pin := MojoGrimoire.Core.FloatNumber.truncate?)
*Definition: conversion between number types.* A number converts through
its mathematical value, where true is $`1` and false is $`0`. An integer
type keeps the value of an integer modulo $`2^w`, with $`w` its width. A
floating-point type rounds the value once to one that it holds. The boolean
scalar is true for any value but $`0`. An integer literal converts in the
same way: `Int8(200)` is $`-56`, `Float32(16777217)` is `16777216.0` and
`Scalar[DType.bool](2)` is true.

A floating-point number converts to an integer type by dropping its
fraction: `Int(-2.7)` is $`-2`. When the integer type does not hold the
result, or the number is an infinity or a NaN, there is no converted value.
:::

:::readable MojoGrimoire.Core.Number.ofLiteral? MojoGrimoire.Core.Number.settled (pin := MojoGrimoire.Core.ScalarFloat.ofLiteral)
*Definition: the type of a floating-point literal.* A floating-point
literal has an exact value. It takes a floating-point type by rounding that
value once, and `Float64` where nothing gives it another type. It takes no
integer type, even when its value is whole.
:::

:::readable MojoGrimoire.Core.Number.truth MojoGrimoire.Core.Number.show? (pin := MojoGrimoire.Core.FloatNumber.toBool) (pin := MojoGrimoire.Core.ScalarFloat.render)
*Definition: truth and text.* A number is true when it is not zero, and
so is a NaN. An integer is written in decimal, with a `-` before a negative value,
the boolean scalar as `True` or `False`, and a floating-point number by the
rules for printing one. A `Float4_e2m1fn` has no text.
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
MojoGrimoire.Core.NumTy 14795751172626021800

MojoGrimoire.Core.NumTy.name 17115327272769759092

MojoGrimoire.Core.NumTy.ofName? 3407205643105183145

MojoGrimoire.Core.NumTy.ofPrelude? 9355959469925315858

MojoGrimoire.Core.NumTy.ofDType? 6891703875841203112

MojoGrimoire.Core.NumTy.simdName 10928387190419297359

MojoGrimoire.Core.NumTy.key 18290570475612689843

MojoGrimoire.Core.NumTy.ofKey? 2402847065525082632

MojoGrimoire.Core.Number 14011383565980435483

MojoGrimoire.Core.Number.ty 10753524422608549427

MojoGrimoire.Core.Number.ofInt 17370661741731741587

MojoGrimoire.Core.ScalarInt.ofInt 693476954959724768

MojoGrimoire.Core.Number.truth 5842663789158416627

MojoGrimoire.Core.IntDivision 4850715357633576328

MojoGrimoire.Core.IntDivision.settled 5630468028535701809

MojoGrimoire.Core.IntKind.width 4239603823089254774

MojoGrimoire.Core.IntKind.signed 8418571398775359591

MojoGrimoire.Core.NumTy.all 18343886154167035538

MojoGrimoire.Core.NumTy.isInt 795133026133833792

MojoGrimoire.Core.NumTy.isFloat 14362474579781249948

MojoGrimoire.Core.Number.value 12870760136478011429

MojoGrimoire.Core.Number.toInt? 1794935969255963948

MojoGrimoire.Core.Number.cast? 8603685692609129461

MojoGrimoire.Core.ScalarFloat.ofInt 8241367595390293542

MojoGrimoire.Core.ScalarFloat.cast 12081445404907156817

MojoGrimoire.Core.FloatNumber.truncate? 293652479579470427

MojoGrimoire.Core.Number.ofLiteral? 14174056310568529244

MojoGrimoire.Core.Number.settled 6957424615997145337

MojoGrimoire.Core.ScalarFloat.ofLiteral 8227217629862595498

MojoGrimoire.Core.Number.show? 17578920727923370402

MojoGrimoire.Core.FloatNumber.toBool 13169503225850844850

MojoGrimoire.Core.ScalarFloat.render 14657606400686307450

MojoGrimoire.Core.NumTy.dtypeName 14189049288477542574

MojoGrimoire.Core.NumTy.settled 1592254756919893833
```
