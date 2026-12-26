import VersoManual
import MojoGrimoire.Parse.EntryNeeds
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What methods of entries need" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.unmetEntryMethod?
*Rule: methods that destroy an entry.* `d[k] = v`, `pop`, `update`, `setdefault`, `clear`,
`|` and `|=` of a dictionary, and `add` and `clear` of a set, need keys and values that
can be destroyed. For a type parameter $`K` without the bound `Deinitable`, `d[k] = v` is
an `unprovenConstraint` error, and for a type that is not `Deinitable` a
`violatedConstraint` error. `o.or_else(d)` of an optional value needs the same of what it holds.
:::

```pins
MojoGrimoire.Parse.unmetEntryMethod? 12352438899149462621
```
