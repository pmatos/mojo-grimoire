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
`violatedConstraint` error. `o.or_else(d)` of an optional value needs the same of what it holds, and so do the methods of a `Deque` that add
elements, and `clear` of a `Deque` and of a `LinkedList`. A `LinkedList` takes elements of any type.
:::

:::readable MojoGrimoire.Parse.unmetEntryCall?
*Rule: the other errors of such a call.* Where a type parameter stands for a key, a value or an element, an argument
that has an error of its own comes before the missing bound, and so does one of another type: `typeMismatch`, or
`noMatchingMethod` for `pop`. To copy a value whose type lacks `Copyable` is such an error.
:::

:::readable MojoGrimoire.Parse.endedByValue?
*Rule: `deinit_with` takes no function by value.* `x^.deinit_with(f)` takes the name of a function or a closure. A
variable or a parameter `f` that holds a function is `typeMismatch`.
:::

```pins
MojoGrimoire.Parse.unmetEntryMethod? 4552850982468149333

MojoGrimoire.Parse.unmetEntryCall? 16455525589823075587

MojoGrimoire.Parse.endedByValue? 16590755128831808713
```
