import VersoManual
import MojoGrimoire.Comptime.OwnIndex
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Values that stand for an index with parameters in brackets: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.indexedOperand MojoGrimoire.Comptime.ownIndex MojoGrimoire.Comptime.ownIndices
*Rule: an index of a type of the program.* The index of an element of the library's types,
and each argument of `range`, may be a value of a type that conforms to `Indexer`, a
type parameter with that bound too. An index of such a value by a getter of the
program goes to the getter as it is.
:::

:::readable MojoGrimoire.Comptime.unreadIndex?
*Rule: a subscript that a constant does not have.* The getter is looked for before the
value is made. So for a type that has none the subscript is `notAList`, and one with
several indices of a list is `noMatchingMethod`, though the running program
could not have the value either.
:::

```pins
MojoGrimoire.Comptime.indexedOperand 15531814009805050935

MojoGrimoire.Comptime.ownIndex 6372511426846347330

MojoGrimoire.Comptime.ownIndices 10274502519845046619

MojoGrimoire.Comptime.unreadIndex? 11004531240849918516
```
