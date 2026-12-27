import VersoManual
import MojoGrimoire.Parse.Deques
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Making deques and linked lists" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.sequenceOf MojoGrimoire.Parse.sequenceCall?
*Rule: the elements.* `Deque[T](a, b, …)` and `LinkedList[T](a, b, …)` move each
value in, once it is a $`T`. Without `[T]` the first value gives the type. A value that does not convert
leaves no matching initializer. So does a keyword such as `capacity` with a value that has not its type. A literal `[a, b, …]` where such a type is expected makes the same. `Deque(elements=xs)` takes a list, which gives the type too. Where the elements must be destroyed by a call,
no argument by keyword fits an initializer (`noMatchingInit`).
:::

```pins

MojoGrimoire.Parse.sequenceOf 17253390885143712898

MojoGrimoire.Parse.sequenceCall? 13634136771795965057
```
