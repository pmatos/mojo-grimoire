import VersoManual
import MojoGrimoire.Parse.EndsSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Closures that end what a value holds" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.endedLines
*Rule: the order in which a closure takes the values.* `c^.deinit_with(f)` gives `f` the elements of an array, a deque and
a linked list from the first to the last, the entries of a dictionary and the keys of a set in the order in which they were
added, and the value of an optional value that holds one. Of several `ArcPointer`s to one value only the last to end
gives it to `f`. An `OwnedPointer` gives its value and then its memory back. A variant that holds a value of another type than
`f` takes stops the program.
:::

:::readable MojoGrimoire.Parse.endedSource
*Definition: ending a value by a closure.* A function takes the value, the closure and the variables that the closure refers
to. It calls the closure for each value that it takes out.
:::

```pins
MojoGrimoire.Parse.endedLines 9593224745088039464

MojoGrimoire.Parse.endedSource 1767792157816168394
```
