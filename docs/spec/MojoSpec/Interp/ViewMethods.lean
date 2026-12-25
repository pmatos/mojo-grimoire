import VersoManual
import MojoGrimoire.Interp.ViewMethods
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What the methods of a view do" =>

:::moduleDocs
:::

A contiguous slice, `p[a:b]`, gives a view of a list, of an array or of
another view.

:::readable MojoGrimoire.Interp.viewSlice
*Definition: a contiguous slice.* An omitted start is $`0`, and an omitted
end is the length. The bounds are not adjusted, as those of a strided slice
are: they must satisfy $`0 \le a \le b \le n`, where $`n` is the length.
Otherwise the program fails. A slice of a view is a view of the same list
or array.
:::

:::readable MojoGrimoire.Interp.viewStore
*Definition: copying into a view.* Each element is destroyed, and then the
copy that takes its place is made, before the next element.
:::

:::readable MojoGrimoire.Interp.viewMethodRun
*Definition: the methods of a view.*

- A copy of a view is a view of the same elements.
- A traversal reads the length once, before the first element.
- `len` gives the length, and a view is true when it has an element.
- Two views are equal when they have the same length and no element differs
  from the element at the same position, by `__ne__`. The comparison stops
  at the first that differs. Views of the same elements are equal, and none
  of their elements is compared. A list takes the place of either view.
- `__contains__` compares each element with its argument by `__eq__`, up to
  the first that is equal.
- `fill` copies its argument into each element, and `copy_from` copies the
  elements of a view or a list of the same length.
- `reverse` reverses the elements in place.
- `swap_elements` exchanges two elements, with the moves that a list makes. It copies and
  destroys nothing. It raises an `Error` when an index is greater than the length, which `unsafe_swap_elements` does not.

A copy from a view of another length, and any other swap at an index outside the
view, have no defined behaviour.
:::

```pins
MojoGrimoire.Interp.viewSlice 2233348923259280335

MojoGrimoire.Interp.viewStore 4291788276661491739

MojoGrimoire.Interp.viewMethodRun 11900959727116496848
```
