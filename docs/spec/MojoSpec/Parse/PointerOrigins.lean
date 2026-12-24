import VersoManual
import MojoGrimoire.Parse.PointerOrigins
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Origins that a function declares" =>

:::moduleDocs
:::

The types of the parameters of a function may name the parameters before them,
and the type of its result may name all of them.

:::readable MojoGrimoire.Parse.openOrigins
*Rule: an origin left to the caller.* Each parameter `p: Pointer[T, _]` has an
origin of its own, whatever pointer the caller passes. Without a word on it, the
pointer can change its target when the caller's can.
:::

:::readable MojoGrimoire.Parse.paramLocated MojoGrimoire.Parse.FunDecl.namesPointer MojoGrimoire.Parse.FunDecl.origins MojoGrimoire.Parse.declaredOrigins
*Rule: the parameters as places.* In a signature, a pointer to a `mut` or `var`
parameter can change it, and a pointer to a `read` parameter cannot. A pointer
to a `ref` parameter can when the caller's place can change. A signature that
names no pointer has no origins to find (`namesPointer`).
:::

```pins
MojoGrimoire.Parse.openOrigins 15524240340080369870

MojoGrimoire.Parse.paramLocated 7626915950940145768

MojoGrimoire.Parse.FunDecl.namesPointer 10518332509717274127

MojoGrimoire.Parse.FunDecl.origins 11008882474883344846

MojoGrimoire.Parse.declaredOrigins 5310568283354459746
```
