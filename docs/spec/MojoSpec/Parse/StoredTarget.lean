import VersoManual
import MojoGrimoire.Parse.StoredTarget
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Loops that assign to a place" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.isStored MojoGrimoire.Parse.isField MojoGrimoire.Parse.storedTarget
*Definition: a loop that assigns to a place.* In `for p in xs`, where $`p` is no
single name, each round assigns the next value to $`p`, and declares nothing. When
$`p` is a field of a variable, the assignment starts the body. Otherwise the round
first finds the place, as the declaration `ref r = p` does, with a hidden $`r`, and
then assigns to $`r`. So the calls and the indices in $`p` run once in each round.
A literal, or what a call returns by value, is no place to assign to:
`immutablePlace`.
:::

```pins
MojoGrimoire.Parse.storedTarget 2770403768706392518
```
