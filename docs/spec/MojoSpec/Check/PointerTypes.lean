import VersoManual
import MojoGrimoire.Check.PointerTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Origins in a signature" =>

:::moduleDocs
:::

The type of a parameter or of a result may name an origin by the parameters.
The result `Pointer[Int, origin_of(a)]` points to what the caller passes for
`a`, and `p.origin` is the origin of the pointer that the caller passes for
`p`. Each call puts the places of its arguments there.

:::readable MojoGrimoire.Check.PassedOrigin MojoGrimoire.Check.bindOpen MojoGrimoire.Check.substOrigins
*Rule: the types of a call.* In the types of the parameters and of the result,
a call replaces each parameter in an origin by the places of its argument, and
each origin that the caller gives by that of the argument. A pointer to
a `ref` parameter can change its target when the argument can change.
:::

:::readable MojoGrimoire.Check.pointerNames
*Definition: the names of pointer types.* `MutPointer` can change its target,
`ImmPointer` can only read it, and `Pointer` is either.
:::

:::readable MojoGrimoire.Core.OriginPart.place MojoGrimoire.Core.OriginPart.below
*Definition: the place that an origin names.* It is the variable and its
fields. An element stands for every element of its list. When a call passes a
place for the variable, the same path leads on from that place.
:::

:::readable MojoGrimoire.Check.pointerConv
*Definition: how a pointer argument uses its target.* It counts as an access
that changes the target, unless the pointer or the type of the parameter only
reads.
:::

:::readable MojoGrimoire.Check.refOrigins MojoGrimoire.Check.methodKey MojoGrimoire.Check.namedParts
*Definition: the parts that an origin names.* An origin `a.x` in the result of a
function stands for the field `x` of what is passed for `a`, and `a[0]` for
the elements of what is passed. The origins written before the parameters,
`ref [o] a: T`, belong to the function or the method that the call names.
:::

```pins
MojoGrimoire.Core.OriginPart.below 10837457500243891253

MojoGrimoire.Check.refOrigins 15151197226096174991

MojoGrimoire.Check.methodKey 7125085187828260984

MojoGrimoire.Check.namedParts 2374227566469455708

MojoGrimoire.Check.PassedOrigin 4426855026316526903

MojoGrimoire.Check.bindOpen 7886247242409551871

MojoGrimoire.Check.substOrigins 7972774821327206512

MojoGrimoire.Check.pointerNames 13576386518436498827

MojoGrimoire.Core.OriginPart.place 7023206841056085162

MojoGrimoire.Check.pointerConv 10582296006097098365
```
