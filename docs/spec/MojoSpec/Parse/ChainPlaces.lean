import VersoManual
import MojoGrimoire.Parse.ChainPlaces
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The places in a chain of assignments" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.placesAround MojoGrimoire.Parse.chainPlaces MojoGrimoire.Parse.linkedPlaces MojoGrimoire.Parse.hiddenIndices MojoGrimoire.Parse.declaresIndex MojoGrimoire.Parse.TyEnv.linkLines MojoGrimoire.Parse.TyEnv.firstStore? MojoGrimoire.Parse.TyEnv.linkedLine MojoGrimoire.Parse.TyEnv.linkTo? MojoGrimoire.Parse.linkName
*Rule: a target that a getter gives.* In `a = r[g(1)] = q[g(2)] = f(5)`, where the getters of `r` and `q`
return references and neither has a setter, each getter runs once, right after the indices of its own target:
`g(1)`, the getter of `r`, `g(2)`, the getter of `q`. Then `f` runs, its value is stored in the element of `q`, that
element in the one of `r`, and that one in `a`. No getter runs again for the value of a target. A target with a setter has the value `None`.
:::

```pins
MojoGrimoire.Parse.placesAround 10782387785028120535

MojoGrimoire.Parse.chainPlaces 13891038235508978750

MojoGrimoire.Parse.linkedPlaces 2860684774293708820

MojoGrimoire.Parse.hiddenIndices 3478963624605101035

MojoGrimoire.Parse.declaresIndex 165663664353401765

MojoGrimoire.Parse.TyEnv.linkLines 5940150784209964080

MojoGrimoire.Parse.TyEnv.firstStore? 4235212649584755265

MojoGrimoire.Parse.TyEnv.linkedLine 8442624705639978723

MojoGrimoire.Parse.TyEnv.linkTo? 12249539044089391308

MojoGrimoire.Parse.linkName 11441014509282738673
```
