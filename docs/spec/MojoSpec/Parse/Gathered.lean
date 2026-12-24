import VersoManual
import MojoGrimoire.Parse.Gathered
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "A list of what an iterable gives" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.gatherLoop? MojoGrimoire.Parse.gatheredName MojoGrimoire.Parse.TyEnv.gathered? MojoGrimoire.Parse.TyEnv.gathers
*Definition: iterables that a loop reads.* `List(e)` takes the elements of
$`e` in the order in which a loop over $`e` visits them. The type of the list
is that of the elements, and in `List[T](e)` it must be $`T`, or the call is
`noMatchingInit`. The elements are copied, so they need a copy. A dictionary
gives its keys, and `d.keys()`, `d.values()`, `d.items()` and `reversed` of a
range what a loop over them visits. `enumerate`, `zip` and `map` give
no list: `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.BodyScope.gather
*Rule: making the list.* The list of such an iterable is a hidden variable that
the loop fills before the statement that holds the call:

```
var h = List[T]()
for x in e:
    h.append(x.copy())
```
:::

```pins
MojoGrimoire.Parse.gatheredName 0
```
