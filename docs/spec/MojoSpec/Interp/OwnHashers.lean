import VersoManual
import MojoGrimoire.Interp.OwnHashers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Hashers of the program: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.takingCall MojoGrimoire.Interp.hashCallOf MojoGrimoire.Interp.hashedNumber
*Definition: what a hasher is given.* A hasher of the program is given a value through
the three methods of `Hasher`. A number is given by `_update_with_simd`, with the type of
the number. The hash of a floating-point number gives the unsigned integer with its bits,
and 0 for both zeros. So `Float64(1.5).__hash__(h)` gives a `UInt64`.
:::

:::readable MojoGrimoire.Interp.giveHasher MojoGrimoire.Interp.givenHash
*Rule: a value taken into a hasher of the program.* A number or a `Bool` runs the
`_update_with_simd` of the hasher once, and a text or a view of bytes its `update`, also
when it is empty. A number that the program itself passes to
`_update_with_simd` keeps its type and its value. A vector of several lanes given to
such a hasher is outside the subset. `finish` only reads the hasher, and what
it gives is the hash.
:::

```pins
MojoGrimoire.Interp.takingCall 12557331191659861594

MojoGrimoire.Interp.hashCallOf 12753445169976844802

MojoGrimoire.Interp.hashedNumber 4117091270306291509

MojoGrimoire.Interp.giveHasher 6019698771225490943

MojoGrimoire.Interp.givenHash 11219475938129904547
```
