import VersoManual
import MojoGrimoire.Parse.OutsidePointers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Pointers outside the subset" =>

:::moduleDocs
:::

A variable or an argument that holds a pointer is within the subset where the
type says what the pointer may lead to.

:::readable MojoGrimoire.Parse.outsideHeldPointer MojoGrimoire.Parse.hidesPointer MojoGrimoire.Parse.outsideAnyPointer MojoGrimoire.Parse.pointsAnywhere MojoGrimoire.Parse.endShows MojoGrimoire.Parse.TyEnv.pointersOutside MojoGrimoire.Parse.TyEnv.pointerArgOutside
*Pointers outside the subset.* A pointer in a tuple or in an optional value is
outside the subset, unless its origin is `MutUntrackedOrigin`,
`ImmUntrackedOrigin` or `ImmStaticOrigin`. So is a pointer with an origin of any value, such as
`MutAnyOrigin`, in a function with a variable whose destruction runs code: each
use of such a pointer keeps every variable in scope alive.
:::

```pins
MojoGrimoire.Parse.outsideHeldPointer 16599037041068301078

MojoGrimoire.Parse.hidesPointer 2584958154764037380

MojoGrimoire.Parse.outsideAnyPointer 17138588052397058979

MojoGrimoire.Parse.pointsAnywhere 6008277531887022620

MojoGrimoire.Parse.endShows 5150095364245875905

MojoGrimoire.Parse.TyEnv.pointersOutside 15565089430614724548

MojoGrimoire.Parse.TyEnv.pointerArgOutside 17539302743482346748
```
