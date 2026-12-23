import VersoManual
import MojoGrimoire.Interp.View
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Views" =>

:::moduleDocs
:::

A view, whose type is written `Span[T, _]`, is a small value. It holds the
location of a list or an array, the position of its first element there and
its length. It holds none of the elements, so an element is read, and
written, where it lies.

:::readable MojoGrimoire.Interp.viewElem
*Definition: an element of a view.* The element $`k` of a view is the
element at the first position plus $`k` of the list or the array. The index
$`k` must be at least $`0` and less than the length of the view. Otherwise
the program fails.
:::

:::readable MojoGrimoire.Interp.viewElems MojoGrimoire.Interp.shownList
*Definition: the elements that a view shows.* They are as many elements as
the length of the view, from its first position. Printing a view, and
making a list from one, reads them as they are at that time.
:::

:::readable MojoGrimoire.Interp.Side MojoGrimoire.Interp.below MojoGrimoire.Interp.shownSides
*Definition: the operands of an equality.* An operand is a value, with the
location that it is read from when it has one. The elements of a list or a
view that has a location have locations of their own, so that a method that
compares two of them borrows them where they lie.
:::

```pins
MojoGrimoire.Interp.viewElem 7850721867439812386

MojoGrimoire.Interp.viewElems 14421709911142473255

MojoGrimoire.Interp.shownList 14529723399181461822

MojoGrimoire.Interp.Side 3677809626924116692

MojoGrimoire.Interp.below 872641678235261379

MojoGrimoire.Interp.shownSides 2456472415599539702
```
