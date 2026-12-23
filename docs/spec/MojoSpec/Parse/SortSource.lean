import VersoManual
import MojoGrimoire.Parse.SortSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Sorting" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.sortSource MojoGrimoire.Parse.sortLessSource
*Rule: `sort`.* `sort(xs)` orders the elements of a list or an array in
place, and `sort(xs, f)` by a function that says whether its first argument
goes before its second. Below, `less(a, b)` is `f(a, b)`, or `a < b` without
a function. The list itself stays: a reference to an element is still valid
afterwards, and shows what is in that place then.
:::

:::readable MojoGrimoire.Parse.sortSwapSource
*Definition: an exchange.* The element at $`i` moves out, that at $`j` moves
to $`i`, and the first one to $`j`. When $`i = j` nothing moves.
:::

:::readable MojoGrimoire.Parse.sortPartSource MojoGrimoire.Parse.sortInsertSource
*Rule: the order of the comparisons and moves.* Both can be seen, when `<` or
a move initializer prints, and so can the order of equal elements.

*Fewer than 32 elements: insertion.* For each element after the first, in
order: it moves out; while there is an element before the hole and
`less(moved, before)`, that one moves up into the hole; then the moved
element goes into the hole. Equal elements keep their order.

*32 elements or more: a quicksort*, of the part from $`\mathit{lo}` to the
end. A part that has become shorter than 32 is sorted by insertion.

1. The pivot goes to $`\mathit{lo}`, by three comparisons of the first, the
   middle and the last element, each followed by an exchange when it does
   not hold.
2. When there is an element before the part that is not less than the pivot,
   the two are equal, and the elements equal to the pivot move to the left
   and are left out.
3. Otherwise the elements less than the pivot move to the left. They are
   sorted first, then the rest.

There is no limit on the depth, so some lists take a time that grows with
the square of their length.
:::

:::readable MojoGrimoire.Parse.sortStableSource MojoGrimoire.Parse.sortMergeSource
*Rule: `sort[stable=True]`.* Equal elements keep their order. Runs of 32 elements
are sorted by insertion; the last one may be shorter. Neighbours are then
merged, for widths of 32, 64 and so on, and a run with no neighbour stays. A
merge moves out the smaller of the two first elements, the left one unless
`less(right, left)`, until one run is empty, then what is left of the other.
Then every element moves back, in order.
:::

:::readable MojoGrimoire.Parse.sortFunction?
*Definition: the functions that sort.* `sort` calls others, which no
program can name.
:::

```pins

MojoGrimoire.Parse.sortSource 2026157492365046381

MojoGrimoire.Parse.sortLessSource 13982059722854555994

MojoGrimoire.Parse.sortSwapSource 13912269571517943547

MojoGrimoire.Parse.sortPartSource 16925660966918241315

MojoGrimoire.Parse.sortFunction? 17947519033071789726

MojoGrimoire.Parse.sortInsertSource 16190316990807477990

MojoGrimoire.Parse.sortStableSource 5175811612501646647

MojoGrimoire.Parse.sortMergeSource 17832501220166657050
```
