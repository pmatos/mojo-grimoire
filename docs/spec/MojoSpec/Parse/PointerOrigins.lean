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
pointer can change its target when the caller's can. In `v: V[_]` or `v: V[...]`, each
origin parameter that is left open has an origin of its own.
:::

:::readable MojoGrimoire.Parse.paramLocated MojoGrimoire.Parse.FunDecl.namesPointer MojoGrimoire.Parse.FunDecl.namesField MojoGrimoire.Parse.FunDecl.namesPointee MojoGrimoire.Parse.FunDecl.origins MojoGrimoire.Parse.signatures MojoGrimoire.Parse.declaredOrigins
*Rule: the parameters as places.* In a signature, a pointer to a `mut` or `var`
parameter can change it, and a pointer to a `read` parameter cannot. A pointer
to a `ref` parameter can when the caller's place can change. A signature that
names no pointer has no origins to find (`namesPointer`). Only an origin with a
field in it, such as `origin_of(p.a)`, depends on the declarations of the program
(`namesField`), and one with what a value owns, such as `origin_of(p[])`, on the declaration of the owner
(`namesPointee`).
:::

```pins
MojoGrimoire.Parse.openOrigins 3581990053134859541

MojoGrimoire.Parse.paramLocated 7626915950940145768

MojoGrimoire.Parse.FunDecl.namesPointer 17907113187422270450

MojoGrimoire.Parse.FunDecl.namesField 2889489876302384419

MojoGrimoire.Parse.FunDecl.origins 8695386734199255414

MojoGrimoire.Parse.declaredOrigins 2641352549817854720

MojoGrimoire.Parse.FunDecl.namesPointee 3396782636769600529

MojoGrimoire.Parse.signatures 13169752021089869252
```
