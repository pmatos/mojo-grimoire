import VersoManual
import MojoGrimoire.Parse.LoopElements
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The loop over an iterator" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.namedElement MojoGrimoire.Parse.TyEnv.anyLoop MojoGrimoire.Parse.TyEnv.forLoop
*Rule: the name of an element.* What the iterator gives belongs to the round.
A plain name is that value, with no further move when the body reads the name
itself, and cannot change it. The
names of a pattern refer to the parts of the tuple. `for var` gives variables
that may change.
:::

:::readable MojoGrimoire.Parse.ForLoop.plain
*Rule: a loop over views without `var`.* No assignment can change the name of the loop. For a character or
a byte that the text is cut into, the loop holds the value in a variable that the program cannot name, and gives it
to the name from there.
:::

```pins
MojoGrimoire.Parse.namedElement 1040071708660889007

MojoGrimoire.Parse.ForLoop.plain 17664002416836663524

MojoGrimoire.Parse.TyEnv.anyLoop 13764133816663012531

MojoGrimoire.Parse.TyEnv.forLoop 16305705696021083147
```
