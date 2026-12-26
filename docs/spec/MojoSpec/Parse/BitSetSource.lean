import VersoManual
import MojoGrimoire.Parse.BitSetSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The methods of sets of small numbers" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.bitSetSource
*Rule: what a `BitSet[n]` has.* It holds numbers from 0 to $`n - 1`.
`set(i)`, `clear(i)` and `toggle(i)` add $`i`, take it out or do the one of the two that
changes the set, and `test(i)` says whether it is there. For any other $`i` they stop the program
with `indexOutOfBounds`. `set_all`, `clear_all` and `toggle_all` do the same for every number.
`union`, `intersection` and `difference` give a new set. There are no operators. `len`
counts the numbers, and the set is written as `{3, 7}`.

`BitSet[n](resized_from=b)` holds the numbers of $`b` that are less than $`n`.
:::

:::readable MojoGrimoire.Parse.lanesBitSetSource
*Rule: a set from a vector.* `BitSet(v)` of a vector of $`n` truth values holds the
places whose lane is `True`.
:::

```pins
MojoGrimoire.Parse.bitSetSource 6581961958494265538

MojoGrimoire.Parse.lanesBitSetSource 1507454888582814985
```
