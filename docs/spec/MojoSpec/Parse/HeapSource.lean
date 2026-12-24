import VersoManual
import MojoGrimoire.Parse.HeapSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The methods of heaps" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.heapSource
*Rule: the greatest first.* The elements of a heap are the nodes of a tree in
which none is less than its children. The children of the node $`i` are $`2i + 1` and $`2i + 2`.
Only `<` is asked of the elements.

- `push(x)` puts $`x` last and takes it up: it changes places with its parent
  as long as the parent is less.
- `pop()` gives the root. The last element takes its place and goes down to a
  leaf, always to the place of the greater child, the right one unless it is less than the
  left one, and from there up again as in `push`.
- `peek()` is a reference to the root that cannot change it.
- `pop` and `peek` stop the program when the heap is empty, with
  `indexOutOfBounds`.
:::

```pins

MojoGrimoire.Parse.heapSource 12295062614539008015
```
