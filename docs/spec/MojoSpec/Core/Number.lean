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

:::readable MojoGrimoire.Core.NumTy MojoGrimoire.Core.NumTy.name MojoGrimoire.Core.NumTy.ofName? MojoGrimoire.Core.NumTy.ofPrelude? MojoGrimoire.Core.NumTy.ofDType? MojoGrimoire.Core.NumTy.dtypeName MojoGrimoire.Core.NumTy.simdName MojoGrimoire.Core.NumTy.all MojoGrimoire.Core.NumTy.isInt MojoGrimoire.Core.NumTy.isFloat
*Definition: number types.* A number type is an integer type, a
floating-point type, one of the two special floating-point types or the
boolean scalar. An integer or floating-point type is written with its name,
or with its `DType` field as `Scalar[DType.int8]` or `SIMD[DType.int8, 1]`.
`Byte` is another name of `UInt8`, unless the program declares a struct
of that name. The scalar of `DType.bool` has only the two longer
spellings.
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

MojoGrimoire.Core.NumTy.name 1932115833428094849

MojoGrimoire.Core.NumTy.ofName? 14993745261050676466

MojoGrimoire.Core.NumTy.ofPrelude? 14842026555684484909

MojoGrimoire.Core.NumTy.ofDType? 1006962634569510163

MojoGrimoire.Core.NumTy.simdName 8879355554862339976

MojoGrimoire.Core.NumTy.key 11442577814080452820

MojoGrimoire.Core.NumTy.ofKey? 2773075684804885407

MojoGrimoire.Core.Number 14011383565980435483

MojoGrimoire.Core.Number.ty 5954831269607313354

MojoGrimoire.Core.Number.ofInt 864531371149240249

MojoGrimoire.Core.ScalarInt.ofInt 3646812168337981020

MojoGrimoire.Core.Number.truth 2789203573420386280

MojoGrimoire.Core.IntDivision 4850715357633576328

MojoGrimoire.Core.IntDivision.settled 732331977868663947

MojoGrimoire.Core.IntKind.width 4760916758207829325

MojoGrimoire.Core.IntKind.signed 2246795159117466663

MojoGrimoire.Core.NumTy.all 8485929203339710149

MojoGrimoire.Core.NumTy.isInt 4534805510161596148

MojoGrimoire.Core.NumTy.isFloat 1111842246104948421

MojoGrimoire.Core.Number.value 6212783438929926923

MojoGrimoire.Core.Number.toInt? 10235341180082133410

MojoGrimoire.Core.Number.cast? 5421050068149660102

MojoGrimoire.Core.ScalarFloat.ofInt 10872143211978955443

MojoGrimoire.Core.ScalarFloat.cast 6985833416820160992

MojoGrimoire.Core.FloatNumber.truncate? 797184126097541389

MojoGrimoire.Core.Number.ofLiteral? 8507850371464654596

MojoGrimoire.Core.Number.settled 15657712806109230783

MojoGrimoire.Core.ScalarFloat.ofLiteral 2548935063313467760

MojoGrimoire.Core.Number.show? 4965097934777853883

MojoGrimoire.Core.FloatNumber.toBool 6942179838380181548

MojoGrimoire.Core.ScalarFloat.render 6707467130514213344
```
