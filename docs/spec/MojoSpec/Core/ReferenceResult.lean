import VersoManual
import MojoGrimoire.Core.ReferenceResult
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Function types whose result is a reference: readable blocks" =>

:::moduleDocs
:::

The name of a function whose result is a reference is a value like that of any other function. A
call of the value then gives the place that a call of the function gives:

```
def count(mut s: Shop) -> ref[s.n] Int:
    return s.n

var h = count
h(shop) += 1  # changes shop.n
```

:::readable MojoGrimoire.Core.referenceMark MojoGrimoire.Core.OriginPart.anyIndex MojoGrimoire.Core.referenceResult MojoGrimoire.Core.referencePlaces? MojoGrimoire.Core.referenceResult?
*Notation: the result with its places.* The type of `count` is
`def(mut s: Shop) thin -> ref[s.n] Int`. Its result has two parts: the places into which the reference may point,
and the type of the value there.
:::

:::readable MojoGrimoire.Core.positionName MojoGrimoire.Core.resultByPosition
*Rule: which places.* A place is told by the position of its parameter and by the part of it. So the names of the
parameters do not matter, nor the order of several places, nor which element of a list it is:
`ref[a, b]` and `ref[b, a]` are one result.
:::

:::readable MojoGrimoire.Core.takesReference MojoGrimoire.Core.leavesChange
*Definition: functions with a `ref` parameter.* The type of such a function says `ref` before the type of the
parameter. The function has a hidden parameter in brackets, the origin of the argument, which each call gives.
So has a function with a parameter `Span[T, _]` or `Pointer[T, _]`, or a list, an `Optional`, a tuple or a struct
that holds one: its type leaves open whether what it is given may change. `ImmSpan[T, _]`, `MutPointer[T, _]`
and `StringSpan` say it, so their functions are values as any other.
:::

:::readable MojoGrimoire.Core.resultConverts
*Rule: conversion of the result.* A reference converts to one into more places: `ref[s.n]` to `ref[s]`, and
`ref[a]` to `ref[a, b]`, never the other way. What a call then borrows is what the type says. An element of a list is
no part of the list here. A reference also converts to the value it names, and each call then copies that
value, even one that only `.copy()` copies. A function that returns a value converts to no type with a reference.
:::

:::readable MojoGrimoire.Core.rootsConvert
*Rule: the parameters behind a reference.* Where both results are references, each parameter that the function's own
reference points into is passed in the same way in both, or is only read where the other says `ref`. The
others follow the rule for all functions.
:::

```pins
MojoGrimoire.Core.referenceMark 13419589000689041094

MojoGrimoire.Core.referenceResult 15356417057201927608

MojoGrimoire.Core.referencePlaces? 6426239027515307128

MojoGrimoire.Core.referenceResult? 4881559406609690487

MojoGrimoire.Core.positionName 1329263554183413951

MojoGrimoire.Core.resultByPosition 3277839734256056448

MojoGrimoire.Core.resultConverts 650488355387841130

MojoGrimoire.Core.takesReference 482083638137653457

MojoGrimoire.Core.rootsConvert 995785958993004117
MojoGrimoire.Core.leavesChange 6997037786790863785

MojoGrimoire.Core.OriginPart.anyIndex 10691443669387940683
```
