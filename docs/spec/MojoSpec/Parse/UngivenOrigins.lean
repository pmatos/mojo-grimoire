import VersoManual
import MojoGrimoire.Parse.UngivenOrigins
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.UngivenOrigins` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Origins that no argument gives: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.leavesOwnOrigin MojoGrimoire.Parse.withUngivenOrigins
*Rule: an origin that no argument gives.* In `V(raw=n)`, the origin `o` of `struct V[o: Origin]` is that of an argument
whose parameter has a type with `Self.o`. If the initializer has no such parameter, only brackets give the origin, as in
`V[ImmStaticOrigin](raw=n)`. A call without them fits no initializer. The type that the place of the call expects does
not give it: `var v: V[ImmStaticOrigin] = V(raw=n)` is an error too. Inside the struct, `Self(raw=n)` has the origin of
`Self`.
:::

```pins
MojoGrimoire.Parse.leavesOwnOrigin 6440910213791895731

MojoGrimoire.Parse.withUngivenOrigins 1399108754692736476
```
