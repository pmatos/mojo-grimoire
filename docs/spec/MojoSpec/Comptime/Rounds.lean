import VersoManual
import MojoGrimoire.Comptime.Rounds
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The rounds of a loop of compile time: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.visited MojoGrimoire.Comptime.roundsLoop
*Rule: `comptime for`.* The body runs once for each value of a `range`, a list
or an array known at compile time, with the variable of the loop as a constant.
`break` and `continue` work as in a loop of the running program, and the
variables declared in the body die at the end of each round.
:::

```pins
MojoGrimoire.Comptime.visited 15413928930927539550

MojoGrimoire.Comptime.roundsLoop 16890469355223250528
```
