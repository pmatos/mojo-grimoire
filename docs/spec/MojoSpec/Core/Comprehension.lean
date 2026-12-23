import VersoManual
import MojoGrimoire.Core.Comprehension
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Names for comprehensions" =>

:::moduleDocs
:::

A comprehension `[e for x in xs if c]` has *clauses*, each a `for` or an `if`,
and an *element* `e`. No program can spell the names of this section.

:::readable MojoGrimoire.Core.listCompCall MojoGrimoire.Core.whenCall MojoGrimoire.Core.elementCall
*Definition: the comprehension as a call.* `[e for x in xs if c]` is
`$listcomp(for(x, xs, $when(c, $each(e))))`, where `for` stands for the call
that begins a `for` loop which binds its target in the same way. The loops and
tests that it abbreviates replace it once the types are known.
:::

```pins
MojoGrimoire.Core.listCompCall 13037298351707815752

MojoGrimoire.Core.whenCall 11892127176493337294

MojoGrimoire.Core.elementCall 14150324634011455772
```
