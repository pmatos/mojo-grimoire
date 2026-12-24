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
name `MutPointer` or `ImmPointer` or an argument `mut=` says so. The type of a
cast that only names an origin takes the type of the target from the pointer.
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

:::readable MojoGrimoire.Check.pointerCost MojoGrimoire.Check.pointerBindings
*Rule: pointers in the choice of an overload.* A pointer to a value of the
parameter's type $`T` fits these parameters, with these conversions:

- `Pointer[T, _]`, or an origin parameter of the bound `Origin`: any pointer,
  with none;
- `MutPointer[T, _]`, or the bound `MutOrigin`: a pointer that can change its
  target, with none;
- `ImmPointer[T, _]`, or the bound `ImmOrigin`: any pointer, with none when it
  only reads and one when it can change its target;
- a pointer type with a named origin: a pointer of that type, with none, and one
  that converts to it, with one.

The first form binds two parameters more, the origin and whether the target can
change. The next two bind one more, the origin. Several pointers with one origin
parameter bind it once.
:::

:::readable MojoGrimoire.Check.pointerGiven
*Rule: a pointer type before its arguments.* `ImmPointer[T, o](to=x)` may do
both at once: it may name more places than $`x` and give up changing it. An
address fits every type of target.
:::

:::readable MojoGrimoire.Check.pointerMismatch
*Rule: the error of a conversion.* A pointer that does not convert is
`typeMismatch` when the expected pointer can change its target, or when neither
origin names a place. A failed conversion to a pointer that only reads
is `unprovenConstraint`. As the argument of a call it is
`typeMismatch`.
:::

:::readable MojoGrimoire.Check.joinPointers
*Definition: the common type of two pointers.* Two pointers to values of one
type have a common type, whose origin has the places of both.
:::

```pins
MojoGrimoire.Check.pointerTy? 15495234388948214309

MojoGrimoire.Check.isPointer 11903358509009331317

MojoGrimoire.Check.holdsPointer 12110852119184109362

MojoGrimoire.Check.originParts 13192535358918617448

MojoGrimoire.Check.pointedParts 4582961088651803727

MojoGrimoire.Check.mapOrigins 8724729315821873393

MojoGrimoire.Check.leavesOrigin 16753214561254797880

MojoGrimoire.Check.fillPointer 15350415543520984168

MojoGrimoire.Check.originWithin 7312808519601649271

MojoGrimoire.Check.originConverts 13214463402252703036

MojoGrimoire.Check.pointerConverts 5196339153858999306

MojoGrimoire.Check.pointerGiven 6217098650750568959

MojoGrimoire.Check.pointerMismatch 8764981985643965570

MojoGrimoire.Check.joinPointers 1413397589796443335

MojoGrimoire.Check.pointerCost 17758308374549592239

MojoGrimoire.Check.pointerBindings 16501908046661946599
```
