import VersoManual
import MojoGrimoire.Check.PointerConvert
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Conversion of pointers" =>

:::moduleDocs
:::

A pointer is a small value, and a copy of it points to the same target. Where a
pointer of another type is expected, it converts without a call if the new type
promises no more than the old one.

:::readable MojoGrimoire.Check.pointerTy? MojoGrimoire.Check.isPointer MojoGrimoire.Check.holdsPointer MojoGrimoire.Check.originParts MojoGrimoire.Check.pointedParts
*Definition: what a pointer type says.* It has three parts: the type of the
target, whether the pointer can change the target, and the origin. The pointers
that a value holds include those in the elements of a list or an array.
:::

:::readable MojoGrimoire.Check.mapOrigins MojoGrimoire.Check.leavesOrigin MojoGrimoire.Check.fillPointer
*Definition: a type that leaves out the origin.* `Pointer[T]` and
`Pointer[T, _]` take the origin from the pointer that the value is made of.
They also take from it whether the pointer can change its target, unless the
name `MutPointer` or `ImmPointer` or an argument `mut=` says so.
:::

:::readable MojoGrimoire.Check.originWithin MojoGrimoire.Check.originConverts MojoGrimoire.Check.pointerConverts
*Rule: conversion.* A pointer to a value of type $`T` converts to another
pointer type for $`T` in two cases:

- both can change their target, or both can only read it, and every place of
  the first origin is within a place of the second;
- the second can only read, and both have the same origin.

So one conversion may add places to the origin or give up changing the target,
but not both. An untracked origin converts to every origin. Only an origin of
any value takes one of any value.
:::

:::readable MojoGrimoire.Check.pointerGiven
*Rule: a pointer type before its arguments.* `ImmPointer[T, o](to=x)` may do
both at once: it may name more places than $`x` and give up changing it.
:::

:::readable MojoGrimoire.Check.pointerMismatch
*Rule: the error of a conversion.* A pointer that does not convert is
`typeMismatch` when the expected pointer can change its target, or when neither
origin names a place. A failed conversion to a pointer that only reads has an
error with no class of its own. As the argument of a call it is
`typeMismatch`.
:::

:::readable MojoGrimoire.Check.joinPointers
*Definition: the common type of two pointers.* Two pointers to values of one
type have a common type, whose origin has the places of both.
:::

```pins
MojoGrimoire.Check.pointerTy? 0

MojoGrimoire.Check.isPointer 0

MojoGrimoire.Check.holdsPointer 0

MojoGrimoire.Check.originParts 0

MojoGrimoire.Check.pointedParts 0

MojoGrimoire.Check.mapOrigins 0

MojoGrimoire.Check.leavesOrigin 0

MojoGrimoire.Check.fillPointer 0

MojoGrimoire.Check.originWithin 0

MojoGrimoire.Check.originConverts 0

MojoGrimoire.Check.pointerConverts 0

MojoGrimoire.Check.pointerGiven 0

MojoGrimoire.Check.pointerMismatch 0

MojoGrimoire.Check.joinPointers 0
```
