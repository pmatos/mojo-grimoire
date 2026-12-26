import VersoManual
import MojoGrimoire.Comptime.SignatureClaims
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Claims in a signature: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.withInherited MojoGrimoire.Comptime.claimedTraits MojoGrimoire.Comptime.boundsNamed?
*Definition: what is known of a type.* Its bounds, with all that they inherit, and each claim of the `where`
on its own. `conforms_to(T, A & B)` is one claim of both.
:::

:::readable MojoGrimoire.Comptime.splitBounds? MojoGrimoire.Comptime.refuseSplit
*Rule: bounds in a signature are proved together.* Let `struct W[E: Writable & Copyable]` be declared. In
the type of a parameter or of the result, `W[T]` takes both traits from the bounds of `T`, or both from
the claims that say more than those bounds. In
```
def f[T: Copyable]() -> W[T] where conforms_to(T, Writable):
    return W[T]()
```
each gives one, which is `unprovenConstraint`. With `conforms_to(T, Writable & Copyable)` it is
accepted. In a body it does not matter where they come from.
:::

```pins

MojoGrimoire.Comptime.withInherited 3667953789872089577

MojoGrimoire.Comptime.claimedTraits 13764211503682092226

MojoGrimoire.Comptime.boundsNamed? 6613872984757094107

MojoGrimoire.Comptime.splitBounds? 4786915974094813152

MojoGrimoire.Comptime.refuseSplit 9811349962440963687
```
