import VersoManual
import MojoGrimoire.Comptime.Names
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Looking a name up: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.Reader
*Definition: the parts of expansion.* Reading an expression, a place, a type
and a block gives what stands for each in the program without compile-time
code. Reading an expression at compile time gives what it means.
:::

:::readable MojoGrimoire.Comptime.sourceStruct? MojoGrimoire.Comptime.signature? MojoGrimoire.Comptime.declScope MojoGrimoire.Comptime.constMeanings MojoGrimoire.Comptime.constantOf MojoGrimoire.Comptime.promised
*Definition: constants and their declarations.* A constant belongs to the
file, to a struct or a trait, or to a block. `comptime a, b = e` declares one
for each part of `e`. A constant that a trait declares without a value is known
of a type parameter with that trait only by its type or its bounds.
:::

:::readable MojoGrimoire.Comptime.force
*Rule: a constant is computed when it is used.* It is computed at most once
for each set of values of the parameters around it, in the scope of its own
declaration. A constant that nothing uses is checked, but not computed. One
that needs its own value is `recursiveStruct`.
:::

:::readable MojoGrimoire.Comptime.memberOf MojoGrimoire.Comptime.isMemberName
*Rule: members of types.* In a struct, `Self.k` is the parameter or the
constant `k` of the struct. `P[3].k` is that of the type `P[3]`, and `p.k` that
of the type of the value `p`. A constant that a trait gives a value belongs to
every struct with the trait that gives none of its own.
:::

:::readable MojoGrimoire.Comptime.typeOf MojoGrimoire.Comptime.preludeType? MojoGrimoire.Comptime.dynamicError
*Definition: variables in compile-time code.* A variable of the running
program has no value at compile time, so using one there is `valueAsType`, or
the error of its type.
:::

```pins

MojoGrimoire.Comptime.Reader 5288690669486932734

MojoGrimoire.Comptime.sourceStruct? 1494428288987611636

MojoGrimoire.Comptime.signature? 2195178376803033408

MojoGrimoire.Comptime.declScope 4357380519083198361

MojoGrimoire.Comptime.constMeanings 4194939068962819808

MojoGrimoire.Comptime.constantOf 11610307783122775563

MojoGrimoire.Comptime.promised 13937899864331682247

MojoGrimoire.Comptime.force 4727409158327471623

MojoGrimoire.Comptime.memberOf 16390413453491004043

MojoGrimoire.Comptime.isMemberName 15281084342677619764

MojoGrimoire.Comptime.typeOf 2009503267029949592

MojoGrimoire.Comptime.preludeType? 4204381866119015274

MojoGrimoire.Comptime.dynamicError 14688020747372711325
```
