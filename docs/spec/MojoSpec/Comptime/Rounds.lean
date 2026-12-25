import VersoManual
import MojoGrimoire.Comptime.Rounds
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The rounds of a loop of compile time: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.rangeBounds MojoGrimoire.Comptime.visited MojoGrimoire.Comptime.roundsLoop
*Rule: `comptime for`.* The body runs once for each value of a `range`, a list
or an array known at compile time, with the variable of the loop as a constant.
`break` and `continue` work as in a loop of the running program, and the
variables declared in the body die at the end of each round. A `range` takes its
bounds by the names `start`, `end` and `step` too, and one whose step is 0 has no
values. A block after `else` runs when no `break` ended the loop, and does not know
the variable of the loop.
:::

```pins
MojoGrimoire.Comptime.visited 6589738041086602067

MojoGrimoire.Comptime.roundsLoop 16890469355223250528

MojoGrimoire.Comptime.rangeBounds 9208193013880071752
```
