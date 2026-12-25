import VersoManual
import MojoGrimoire.Comptime.Places
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Places in compile-time code" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.partCall MojoGrimoire.Comptime.readPart?
*Rule: a getter or a setter with parameters in brackets.* `q[i]` runs the declaration of
`__getitem__` that fits best, and `q[i] = e` that of `__setitem__`, as a call of the method
by name does. The index and the value give the parameters. The same holds for an
attribute. When no `__setitem__` fits and the struct has no `__getitem__`, the assignment is a
`missingMethod` of the getter.
:::

:::readable MojoGrimoire.Comptime.isVariantType MojoGrimoire.Comptime.heldPlaceOf MojoGrimoire.Comptime.indexOf MojoGrimoire.Comptime.packPart? MojoGrimoire.Comptime.placeStep
*Definition: places.* A place that starts at a constant is a part of the value
made for the use. An element of a tuple needs an index known at compile time:
a literal, a constant or a parameter. Brackets after a constant of a struct with a
`__getitem__` are a subscript of its value. The index of a variant is a type. A type
that takes no parameters has no brackets: `arityMismatch`. The name of a type or
a trait where a place is expected stays that name, and `S.m` is the method `m` of the
struct `S` as a value. The two parts of a
pack of registers are values and no places. An index that is only known when the
program runs is `valueAsType` there, and what another index gives has a type
without operations.
:::

```pins
MojoGrimoire.Comptime.partCall 12862360939194252060

MojoGrimoire.Comptime.readPart? 7400793207287065401

MojoGrimoire.Comptime.isVariantType 10844200516059690277

MojoGrimoire.Comptime.heldPlaceOf 9519380888181032709

MojoGrimoire.Comptime.indexOf 2110815061670274996

MojoGrimoire.Comptime.packPart? 14139416083291656177

MojoGrimoire.Comptime.placeStep 13657643232204232234
```
