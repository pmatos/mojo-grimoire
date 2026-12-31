import VersoManual
import MojoGrimoire.Parse.Conversion
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Conversions" =>

:::moduleDocs
:::

A call of a type with one value converts the value to that type.

:::readable MojoGrimoire.Parse.noneConversion?
*Rule: a value of `NoneType`.* `NoneType()` and `NoneType(None)` give the one value of the type.
Nothing else makes one: `NoneType(3)` is `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.structConversion
*Definition: conversion of a struct.* A struct that conforms to `Intable`
converts to a number by its `__int__`, one that conforms to `Floatable` to a
`Float64` by its `__float__`, and one that conforms to `Boolable` to a
$`\mathsf{Bool}` by its `__bool__`. The traits `IntableRaising` and
`FloatableRaising` are for methods that may raise. The method alone, with no
conformance, does not suffice: no initializer of `Bool` fits, `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.numberConversion (pin := MojoGrimoire.Core.Number.ofInt)
*Definition: conversion to a number type.* `T(e)` of an integer literal is
the literal's value as a `T`. A floating-point literal converts so to a
floating-point type, and is `violatedConstraint` for any other. Of a number or a $`\mathsf{Bool}` it is the
converted number. Of a struct it converts what `__int__` returns, to an
integer type or the boolean scalar.
A list literal has a rule of its own (`valueOfList`).
Any other value has no conversion, and the program is rejected.
:::

:::readable MojoGrimoire.Parse.TyEnv.errorOfValues
*Rule: an error of values.* `Error(a, b)` has the text of `String(a, b)`, and
writes its arguments as often as that does.
:::

:::readable MojoGrimoire.Parse.TyEnv.conversion MojoGrimoire.Parse.TyEnv.valueConversion MojoGrimoire.Parse.elementsConversion MojoGrimoire.Parse.TyEnv.listMade (pin := MojoGrimoire.Parse.numberCallee?)
*Definition: calls that convert.* A tuple has its own `len`, and `Tuple(…)` its
own rule (`tupleConversion`). With no argument, a number type gives
zero, $`\mathsf{Bool}` gives $`\mathsf{False}` and `NoneType` gives `None`. With more than one argument it gives a vector, or has no
initializer that fits: `noMatchingInit`. A call that is an
operation on vectors comes first (`vectorConversion`), and `SIMD[t](x)` of one number
converts it to the type of the lanes (`vectorOfAny`). `Bool(e)` is the truth
value of a number, a String or a list, but not of a list literal (`valueOfList`). Text converts to and from
$`\mathsf{Int}` by the operations on Strings, and to `Float64` as `atof` reads it.
`String` and `Error` take a text for C as the text it holds (`writtenForeign`).
`Optional(x)` and `Atomic(x)` hold $`x`, and `ArcPointer(x)` and `OwnedPointer(x)` own it. `NoneType()` is a value of the type of `None`. `hash(x)` has its own rule (`hashConversion`), and so
have the asserts (`TyEnv.assertedCall`), the functions of the prelude, such as `min` (`TyEnv.functionCall`) and `ord` (`textFunction`).
`Span(x)` is a view of the elements of $`x`, which may be a list literal, and `List(x)` a list of copies
of them, where $`x` is a list, an array, a view, a range or an optional value,
which has one element or none. An iterator that a variable holds has a rule of its own (`TyEnv.iterValue?`), and
`List[T](x)` walks one too. `List(a, b)`, with more than one value, is `noMatchingInit`. Other iterables give theirs to a loop
(`TyEnv.gathers`), and any other $`x`, a parameter `*xs` among them, is
`noMatchingInit`. `repr(xs)` names the type of a parameter `*xs`.
:::

:::readable MojoGrimoire.Parse.listed
*Definition: what a list is made of.* An optional value stands for the value
that it holds, if any (the number -1 of a file is none), and every other $`x` for itself.
:::

:::readable MojoGrimoire.Parse.TyEnv.typeMember MojoGrimoire.Parse.laneBound? MojoGrimoire.Parse.writtenLength (pin := MojoGrimoire.Parse.numberBound)
*Definition: bounds.* `T.MAX` and the other bounds are constants of the type
$`T`. Read through a variable that is a number, `x.MAX` is the bound of the
variable's type. A type of vectors has the bound of its lanes in every lane, and
`v.length` is the number of lanes, a `SIMDLength`. `Array[T, n].length` is $`n`. The cases of an
`enum` are read in the same two ways, and so are the constants of `String` (`TyEnv.textMember`). `S.m` is the
method `m` of the struct `S` as a value, and what else a type alone gives is read
in the same way (`TyEnv.typeConstant`, `TyEnv.typeMemberValue`).
:::

:::readable MojoGrimoire.Parse.TyEnv.typedSpanOf
*Definition: a view with the type of its elements.* `Span[T](x)` is the view
`Span(x)` when the elements of $`x` have the type $`T`, and the elements of a literal
become values of $`T`. `Span[mut=False, T](x)` and `ImmSpan[T](x)` can only read
them, and `MutSpan[T](x)` needs an $`x` that can change. Any other $`x` is
`noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.heldSpanOf
*Rule: a view with a written origin.* `Span[T, origin_of(p)](x)` and `StringSpan[origin_of(p)](x)` are the views
`Span(x)` and `StringSpan(x)` when the origin of these is the one written, and `noMatchingInit` when it is not. So
`Span[Int, origin_of(a)](a)` is a view for an array `a`, and for a list `a` it is `Span[Int, origin_of(a[0])](a)`.
:::

```pins
MojoGrimoire.Parse.laneBound? 1633274835727686138

MojoGrimoire.Parse.structConversion 2391403495569939346

MojoGrimoire.Parse.numberConversion 17032494302344625515

MojoGrimoire.Core.Number.ofInt 17370661741731741587

MojoGrimoire.Parse.TyEnv.conversion 14884763670116926304

MojoGrimoire.Parse.numberCallee? 2096736350361706900

MojoGrimoire.Parse.TyEnv.typeMember 5276495020557893656

MojoGrimoire.Parse.numberBound 4776907682420173618

MojoGrimoire.Parse.elementsConversion 10543848478268937527

MojoGrimoire.Parse.TyEnv.errorOfValues 923725861094762842

MojoGrimoire.Parse.TyEnv.typedSpanOf 4341107232265878647

MojoGrimoire.Parse.writtenLength 6010075089592506747

MojoGrimoire.Parse.listed 6873866025772149690

MojoGrimoire.Parse.TyEnv.valueConversion 14244099018001423205

MojoGrimoire.Parse.TyEnv.listMade 7762721651120591647

MojoGrimoire.Parse.heldSpanOf 1142742840940135487

MojoGrimoire.Parse.noneConversion? 5335251830486088779
```
