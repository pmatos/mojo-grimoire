import VersoManual
import MojoGrimoire.Core.IteratorGenerics
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The types of iterators" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.iteratorGenerics
*Definition: the kinds of iterators.* Each has a type of its own, which names the types of what an iterator of
that kind holds. `_ListIter` walks a list, an array or a view, and `_OwnedIter` owns the elements that it gives. The
functions `enumerate`, `zip`, `map`, `filter`, `reversed` and those of `itertools` have one kind each. The last four are
the types of ranges.
:::

```pins
MojoGrimoire.Core.iteratorGenerics 9713537337506780938
```
