import VersoManual
import MojoGrimoire.Elab.PatternDeaths
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "When the variables of a pattern die" =>

:::moduleDocs
:::

In `for i, var x in enumerate(xs)`, a hidden variable holds the tuple of each round. The name `i` refers to a part of
it, and `x` is a copy of the other part.

:::readable MojoGrimoire.Elab.takenAfter
*Rule: the tuple dies before a copy of its part.* When the tuple and `x` are used no more at the same point, the tuple dies first
and `x` right after it. Other variables that die there keep their order, the last declared first.
:::

```pins
MojoGrimoire.Elab.takenAfter 2544295069804592113
```
