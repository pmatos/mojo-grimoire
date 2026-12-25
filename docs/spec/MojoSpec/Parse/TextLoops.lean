import VersoManual
import MojoGrimoire.Parse.TextLoops
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Loops over a text" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.loopSource
*Rule: what a loop over a text visits.* `for c in t` visits the grapheme clusters of $`t`,
each a view of it. A call of a method such as `t.codepoint_slices()` as the source of a
loop gives the parts that the loop visits. A literal has no `bytes`. A `for` in a
comprehension visits a text in the same way. Any other source is what `TyEnv.walkedSource` makes of it.
:::

```pins

MojoGrimoire.Parse.TyEnv.loopSource 711003905113272899
```
