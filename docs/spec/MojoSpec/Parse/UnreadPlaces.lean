import VersoManual
import MojoGrimoire.Parse.UnreadPlaces
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Statements that only name a place" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.settableIndices? MojoGrimoire.Parse.fitsIndex
*Definition: a place that could be written.* `s[i]` is such a place when the
struct of $`s` has a `__setitem__` beside its `__getitem__` and $`i` fits the
parameter of the getter. So is `s[i, j]`, when each index fits its own parameter. A dictionary is such a struct.
:::

:::readable MojoGrimoire.Parse.unreadName MojoGrimoire.Parse.unreadPlace? MojoGrimoire.Parse.unreadIndex MojoGrimoire.Parse.unreadIndices? MojoGrimoire.Parse.namedPlace?
*Rule: a line that only names a place.* `s[i]` alone on a line, or a field of it,
calls no getter when it could be written, so an error of the getter is not raised
either. What the indices compute runs all the same, those of $`s` before $`i`, and several in their order, each
value dying before the next is made. Where $`s` is itself what a getter without
a setter gives, that getter is called. Every other place is read as in any
expression.

An index that nothing reads runs only what it computes. A variable, a constant or a transfer `x^` as
the index does nothing, not even use the variable: it may have no value, and
`x^` leaves it where it is. An index `t[j]` that could be written is only named
too, unless the getter takes its index as a `ref`, as that of a dictionary does.
Then the inner getter runs. Any other index is computed, and its value dies at
once.
:::

```pins
MojoGrimoire.Parse.settableIndices? 5445449966034538018

MojoGrimoire.Parse.fitsIndex 3858483482082645616

MojoGrimoire.Parse.unreadPlace? 17583562572101876832

MojoGrimoire.Parse.namedPlace? 1658973897627583605

MojoGrimoire.Parse.unreadIndex 18277375836825008411

MojoGrimoire.Parse.unreadName 3507156048029463292

MojoGrimoire.Parse.unreadIndices? 2529505600444952460
```
