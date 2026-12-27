import VersoManual
import MojoGrimoire.Parse.KeepIf
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Keeping some pairs of a dictionary" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.keepLoop
*Rule: `d.keep_if(f)`.* It calls `f(k, v)` for each pair of $`d`, in the order in which
their keys were stored, and at once takes out the pair for which $`f` gives `False`. $`f`
may change the value, and may use the variables around it. At the end the order of the pairs is packed
(`MojoGrimoire.Core.HashTable.packed`).
:::

:::readable MojoGrimoire.Parse.Stmt.keepingPairs MojoGrimoire.Parse.blockKeepingPairs MojoGrimoire.Parse.withKeepIf
*Definition: where the loop stands.* The loop is that of the statement `d.keep_if(f)`, for a
variable $`d` or a part of one, unless a struct of the program has a method `keep_if`.
:::

```pins
MojoGrimoire.Parse.keepLoop 8263460214804061219

MojoGrimoire.Parse.Stmt.keepingPairs 12674381446571932620

MojoGrimoire.Parse.blockKeepingPairs 5552237028585902182

MojoGrimoire.Parse.withKeepIf 7692845577848926451
```
