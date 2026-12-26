import VersoManual
import MojoGrimoire.Parse.TupleSearch
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Which values `in` can look for among the elements of a tuple" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.searchedAlike MojoGrimoire.Parse.searchable
*Rule: what a tuple can be searched for.* `x in (a, b)` asks for an element that has exactly the type of `x`. With none, a constraint is violated: `1 in ("a", "b")`.
The elements count in their order. A view of another text, or a value of the type of a type parameter, that stands before
the element with the type of `x` leaves the question open, and the program is rejected since the constraint
cannot be proved.
:::

:::readable MojoGrimoire.Parse.searchable_mem
*Theorem: a tuple is searched only for a value of the type of one of its elements.*
:::

:::readable MojoGrimoire.Parse.tupleSearchSource MojoGrimoire.Parse.inTuple
*Rule: the search.* The elements with the type of `x` are compared with it one after the other, and the first that is
equal ends the search.
:::

```pins
MojoGrimoire.Parse.searchedAlike 2400682600618707395

MojoGrimoire.Parse.searchable 11141405331071520117

MojoGrimoire.Parse.searchable_mem 4137763380607333251

MojoGrimoire.Parse.tupleSearchSource 5029436453913537539

MojoGrimoire.Parse.inTuple 9834581516217308879
```
