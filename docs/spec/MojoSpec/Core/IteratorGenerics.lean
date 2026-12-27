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
that kind holds. `_ListIter` walks a list, an array or a view, and `_OwnedIter` owns the elements that it gives. `_TakeEntryIter` takes them out of a dictionary. The
functions `enumerate`, `zip`, `map`, `filter`, `reversed` and those of `itertools` have one kind each, and so have the
methods of a text such as `codepoints`. The last three are the types of ranges, and `_ReversedRange` is that of a
range that goes backwards.
:::

```pins
MojoGrimoire.Core.iteratorGenerics 3339200997954422825
```
