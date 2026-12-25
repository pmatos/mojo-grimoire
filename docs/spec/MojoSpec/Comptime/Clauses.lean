import VersoManual
import MojoGrimoire.Comptime.Clauses
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The clauses of a comprehension: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.linksHold? MojoGrimoire.Comptime.knownChain
*Rule: a chain of known comparisons.* `2 < N < 9` is known when each of its
comparisons is, in an `if` of the running program too.
:::

:::readable MojoGrimoire.Comptime.loopError? MojoGrimoire.Comptime.clauseStep
*Rule: comprehensions.* A name that a comprehension binds hides a constant or a
parameter of the same name within it. A constant that the running program cannot
have, such as a list, is `notMaterializable` where a loop or a comprehension goes
through it. A comprehension in compile-time code is
outside this semantics.
:::

```pins
MojoGrimoire.Comptime.clauseStep 1002537087113852748

MojoGrimoire.Comptime.linksHold? 4124149524925928979

MojoGrimoire.Comptime.knownChain 16064412275309101236

MojoGrimoire.Comptime.loopError? 15683533948088677687
```
