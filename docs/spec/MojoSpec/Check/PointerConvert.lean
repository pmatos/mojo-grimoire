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
that a value holds include those in the elements of a list or an array, and
those in the fields of a struct with origin parameters.
:::

:::readable MojoGrimoire.Check.isHeldView MojoGrimoire.Check.namesPlaces MojoGrimoire.Check.pointerOf
*Definition: views that name their origin.* The type `Span[T, Self.o]` of a field
names the origin of the view, as a pointer type names that of the pointer. Such a view
follows the rules of a pointer: it converts as one, it keeps alive what it shows,
and it is no longer valid after the same changes. The brackets and the operators
of a pointer are not for it.
:::

:::readable MojoGrimoire.Check.onlyPointers
*Definition: values that only point.* A pointer and a list of pointers have no
destruction that a program can see. A struct that holds a pointer can have a
destructor.
:::

:::readable MojoGrimoire.Check.mapOrigins MojoGrimoire.Check.leavesOrigin MojoGrimoire.Check.openElements MojoGrimoire.Check.fillPointer
*Definition: a type that leaves out the origin.* `Pointer[T]` and
`Pointer[T, _]` take the origin from the pointer that the value is made of.
They also take from it whether the pointer can change its target, unless the
name `MutPointer` or `ImmPointer` or an argument `mut=` says so. The type of a
cast that only names an origin takes the type of the target from the pointer. The element type of a list cannot leave
the origin out: `var xs: List[Pointer[Int, _]] = []` is a `typeMismatch`.
:::

:::readable MojoGrimoire.Check.alikeButOrigins
*Definition: alike but for the origins.* Two types are alike when they differ only in the origins that they name. The origins
of a parameter are known only once the arguments are, so what is asked before that compares the rest of the types. A literal of a
text is alike to a view of a text.
:::

:::readable MojoGrimoire.Check.sameElements
*Definition: views of the same elements.* A view fits the type of a view of the same elements that names an origin when
an overload is chosen, and a struct fits the type of `self`, whose origins are open. Whether the origins agree is asked of
the declaration that is chosen.
:::

:::readable MojoGrimoire.Check.leftToArgument MojoGrimoire.Check.fromElements
*Rule: a literal for a parameter with an origin.* A list literal given to a parameter whose type names an origin parameter, as in
`def f(self, a: List[Pointer[Int, Self.o]])`, takes the type of the parameter with the origins that its own elements
name: `f([Pointer(to=x)])` passes a `List[Pointer[Int, origin_of(x)]]`. The call then asks, as for any other
argument, whether that origin fits the one that the receiver has.
:::

:::readable MojoGrimoire.Check.originWithin MojoGrimoire.Check.originConverts MojoGrimoire.Check.widensView MojoGrimoire.Check.pointerConverts
*Rule: conversion.* A pointer to a value of type $`T` converts to another
pointer type for $`T` in two cases:

- both can change their target, or both can only read it, and every place of
  the first origin is within a place of the second;
- the second can only read, and both have the same origin.

So one conversion may add places to the origin or give up changing the target,
but not both. A parameter `Pointer[T, _]` of a function type leaves the origin to the argument, and takes any; one with
`MutPointer` needs a pointer that can change its target. An untracked origin converts to every origin. Only an origin of
any value takes one of any value. A pointer converts to one of any origin, but a view never does, unless its
own origin is that of any value or of memory that never changes.

A struct with origin parameters converts to the same struct when each origin
converts by the first case. It never gives up changing a target.
:::

:::readable MojoGrimoire.Check.pointerCost MojoGrimoire.Check.pointerBindings
*Rule: pointers in the choice of an overload.* A pointer to a value of the
parameter's type $`T` fits these parameters, with these conversions:

- `Pointer[T, _]`, or an origin parameter of the bound `Origin`: any pointer,
  with none;
- `MutPointer[T, _]`, or the bound `MutOrigin`: a pointer that can change its
  target, with none;
- `ImmPointer[T, _]`, or the bound `ImmOrigin`: any pointer, with none when it
  only reads and two when it can change its target;
- a pointer type with a named origin: a pointer of that type, with none, and one
  that converts to it, with two.

The first form binds two parameters more, the origin and whether the target can
change. The next two bind one more, the origin. Several pointers with one origin
parameter bind it once.
:::

:::readable MojoGrimoire.Check.pointerGiven
*Rule: a pointer type before its arguments.* `ImmPointer[T, o](to=x)` may do
both at once: it may name more places than $`x` and give up changing it. An
address fits every type of target.
:::

:::readable MojoGrimoire.Check.samePointers
*Definition: types that differ in origins.* Two pointers, or two values of one struct with
an origin parameter, can differ in the places that their types name.
:::

:::readable MojoGrimoire.Check.pointerMismatch
*Rule: the error of a conversion.* A pointer that does not convert is
`typeMismatch` when the expected pointer can change its target, or when neither
origin names a place. A failed conversion to a pointer that only reads
is `unprovenConstraint`, and so is that of a tuple whose pointers all only read, since each
element is converted. As the argument of a call it is `typeMismatch`.
:::

:::readable MojoGrimoire.Check.joinPointers
*Definition: the common type of two pointers.* Two pointers to values of one
type have a common type, whose origin has the places of both.
:::

```pins
MojoGrimoire.Check.pointerTy? 11365164831159633859

MojoGrimoire.Check.isPointer 11903358509009331317

MojoGrimoire.Check.holdsPointer 16974874481536822597

MojoGrimoire.Check.originParts 489092910860552526

MojoGrimoire.Check.pointedParts 17312699451314645933

MojoGrimoire.Check.mapOrigins 7405333083792038905

MojoGrimoire.Check.leavesOrigin 5000915759673348727

MojoGrimoire.Check.fillPointer 3741351224480811432

MojoGrimoire.Check.originWithin 7312808519601649271

MojoGrimoire.Check.originConverts 13214463402252703036

MojoGrimoire.Check.pointerConverts 7670641548554520005

MojoGrimoire.Check.pointerGiven 1406990713702653159

MojoGrimoire.Check.pointerMismatch 3460942851739720950

MojoGrimoire.Check.joinPointers 6453886079006632885

MojoGrimoire.Check.pointerCost 13702142454978477817

MojoGrimoire.Check.pointerBindings 16501908046661946599

MojoGrimoire.Check.onlyPointers 11355751145718476953

MojoGrimoire.Check.isHeldView 15499420110242380453

MojoGrimoire.Check.namesPlaces 1058493485057409767

MojoGrimoire.Check.pointerOf 14009650583406994390

MojoGrimoire.Check.samePointers 16893217046991361466

MojoGrimoire.Check.alikeButOrigins 17761464638071901468

MojoGrimoire.Check.sameElements 13275133241742400139

MojoGrimoire.Check.leftToArgument 7530634615919167976

MojoGrimoire.Check.fromElements 4564825491862080138

MojoGrimoire.Check.widensView 10988435106690472828

MojoGrimoire.Check.openElements 7329985745517919748
```
