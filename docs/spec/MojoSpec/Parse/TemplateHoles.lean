import VersoManual
import MojoGrimoire.Parse.TemplateHoles
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Values that a t-string refers to" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.madeHole MojoGrimoire.Parse.TyEnv.madeHoles MojoGrimoire.Parse.BodyScope.keepHoles
*Rule: the values in the holes of a t-string.* What a call or an operator in a hole gives, and no
variable holds, lives until the last use of the t-string, or of the value that holds it. Then these values
die, the last one first. `t = (t"{P(1)} {P(2)}", P(3))` destroys the three in the order 3, 2, 1. A t-string that nothing uses
evaluates its holes too.
:::

```pins

MojoGrimoire.Parse.TyEnv.madeHole 3202866965973826470

MojoGrimoire.Parse.TyEnv.madeHoles 3678560678328652941

MojoGrimoire.Parse.BodyScope.keepHoles 10935961438118405490
```
