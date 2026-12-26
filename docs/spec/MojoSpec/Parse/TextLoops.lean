import VersoManual
import MojoGrimoire.Parse.TextLoops
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Loops over a text" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.pairsParts MojoGrimoire.Parse.TyEnv.loopSource
*Rule: what a loop over a text visits.* `for c in t` visits the grapheme clusters of $`t`,
each a view of it. A call of a method such as `t.codepoint_slices()` as the source of a
loop gives the parts that the loop visits. A literal has no `bytes`. A `for` in a
comprehension visits a text in the same way. Any other source is what `TyEnv.walkedSource` makes of it. In a loop over `enumerate`, `zip` or `product` of a list or an array of views the iterator
makes each tuple.
:::

```pins

MojoGrimoire.Parse.pairsParts 13247706561091260031

MojoGrimoire.Parse.TyEnv.loopSource 8631129713564198490
```
