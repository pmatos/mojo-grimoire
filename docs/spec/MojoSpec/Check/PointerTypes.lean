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

:::readable MojoGrimoire.Check.PassedOrigin MojoGrimoire.Check.bindOpen MojoGrimoire.Check.receiverOrigins MojoGrimoire.Check.substOrigins
*Rule: the types of a call.* In the types of the parameters and of the result,
a call replaces each parameter in an origin by the places of its argument, and
each origin that the caller gives by that of the argument. A pointer to
a `ref` parameter can change its target when the argument can change. The type
of the receiver of a library method names places of the caller, which stay as they
are: `p.unsafe_offset(1)` points into the variable that `p` points to, also when that
has the name of the method's parameter, `offset`, or is the `self` of the caller.
:::

:::readable MojoGrimoire.Check.pointerNames
*Definition: the names of pointer types.* `MutPointer` can change its target,
`ImmPointer` can only read it, and `Pointer` is either.
:::

:::readable MojoGrimoire.Core.OriginPart.place
*Definition: the place that an origin names.* It is the variable and its
fields. An element stands for every element of its list.
:::

:::readable MojoGrimoire.Check.pointerConv
*Definition: how a pointer argument uses its target.* It counts as an access
that changes the target, unless the pointer or the type of the parameter only
reads.
:::

```pins
MojoGrimoire.Check.PassedOrigin 4426855026316526903

MojoGrimoire.Check.bindOpen 7886247242409551871

MojoGrimoire.Check.receiverOrigins 12842336568821791629

MojoGrimoire.Check.substOrigins 13681694151727202281

MojoGrimoire.Check.pointerNames 13576386518436498827

MojoGrimoire.Core.OriginPart.place 4998682186714796816

MojoGrimoire.Check.pointerConv 10582296006097098365
```
