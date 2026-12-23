import VersoManual
import MojoGrimoire.Elab.OwnedIndex
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Selecting owned slots in order" =>

:::moduleDocs
:::

Suppose the slots in order of destruction are `self.f`, `x.b` and
`x.a`. A request for `x.a`, `x.b` and `x.a` again selects `x.b` and
then `x.a`. Each occurrence in the owned list has a position. It is
selected once if requested at all.

:::readable MojoGrimoire.Elab.OwnedIndex.Roots MojoGrimoire.Elab.OwnedIndex.Roots.child MojoGrimoire.Elab.OwnedIndex.Roots.update MojoGrimoire.Elab.OwnedIndex.Roots.child_update
*Definition.* Branches of a tree follow the characters of a root
name. At each node the next characters are in code point order.
A missing branch gives an empty tree. Replacing the branch for one
character leaves the others unchanged.
:::

:::readable MojoGrimoire.Elab.OwnedIndex.Roots.bucket MojoGrimoire.Elab.OwnedIndex.Roots.put MojoGrimoire.Elab.OwnedIndex.Roots.bucket_put
Each complete root name has a list of occurrences, even if a longer
name begins with it. Adding an occurrence puts it at the front of
that list and preserves the lists of all other names.
:::

:::readable MojoGrimoire.Elab.OwnedIndex MojoGrimoire.Elab.OwnedIndex.matchesOf MojoGrimoire.Elab.OwnedIndex.Correct
*Definition.* An index pairs this tree with the next free position.
A lookup tests the entire place within its root, distinguishing even
`xs[0]` from `xs[1]`. In a correct index, the next position is the
number of owned slots. A lookup gives exactly the occurrences of its
place, from the last position to the first.
:::

:::readable MojoGrimoire.Elab.OwnedIndex.append MojoGrimoire.Elab.OwnedIndex.Correct.append MojoGrimoire.Elab.OwnedIndex.build MojoGrimoire.Elab.OwnedIndex.build_correct
*Theorem.* Numbering the slots from zero gives a correct index.
Appending slots to any correct index preserves this correspondence
with the longer list. Each new position is greater than every old one.
:::

:::readable MojoGrimoire.Elab.OwnedIndex.merge MojoGrimoire.Elab.OwnedIndex.merge_filter
*Theorem.* Combining two selections of the same descending list
of positions gives the selection by either condition. Equal positions
coincide. Distinct positions of the same place remain distinct.
:::

:::readable MojoGrimoire.Elab.OwnedIndex.positions MojoGrimoire.Elab.OwnedIndex.Correct.positions
A single request gives the positions for one place. For a longer
list of requests, divide it in half and combine the two selections.
This gives exactly the positions of all the requested places in
decreasing order.
:::

:::readable MojoGrimoire.Elab.OwnedIndex.restore MojoGrimoire.Elab.OwnedIndex.restore_value MojoGrimoire.Elab.OwnedIndex.select MojoGrimoire.Elab.OwnedIndex.Correct.select MojoGrimoire.Elab.OwnedIndex.select_build
*Theorem.* Reading the selected places in the opposite order gives
exactly the list obtained by filtering the owned slots by membership
in the request. This holds for empty lists, repeated places and
requests for slots the body does not own.
:::

:::readable MojoGrimoire.Elab.OwnedIndex.contains MojoGrimoire.Elab.OwnedIndex.Correct.contains MojoGrimoire.Elab.OwnedIndex.extend MojoGrimoire.Elab.OwnedIndex.Correct.extend
*Theorem.* A membership test may stop at the first matching place.
When a subscript adds temporaries, test each against the original
slots, then append all the fresh occurrences in order. The resulting
index is correct for the union, even if a temporary occurs twice.
:::

:::readable MojoGrimoire.Elab.OwnedIndex.statements MojoGrimoire.Elab.OwnedIndex.statements_value MojoGrimoire.Elab.OwnedIndex.emit MojoGrimoire.Elab.OwnedIndex.drops MojoGrimoire.Elab.OwnedIndex.Correct.drops
*Theorem.* Discard any selected part held by another selected slot.
For every slot left, choose `dropIfPresent` if destruction depends on
its presence and `drop` otherwise. This gives the same statements,
in the same order, as filtering the owned slots first.
:::

Work counts visits to root characters and edges, bucket entries,
requests, list cells at each split, position comparisons, and the
restoration of slot order. Destruction also counts the search for
an enclosing slot and each emitted statement. Selecting `x.a` can still
inspect every entry for `x`, including sibling fields such as `x.b`.

```pins
MojoGrimoire.Elab.OwnedIndex.Roots 8175162262183240037

MojoGrimoire.Elab.OwnedIndex.Roots.child 9738377048484828466

MojoGrimoire.Elab.OwnedIndex.Roots.update 11373077680462836724

MojoGrimoire.Elab.OwnedIndex.Roots.child_update 2691244472521566738

MojoGrimoire.Elab.OwnedIndex.Roots.bucket 11384256553197530248

MojoGrimoire.Elab.OwnedIndex.Roots.put 3385386148410654282

MojoGrimoire.Elab.OwnedIndex.Roots.bucket_put 16582633974619726471

MojoGrimoire.Elab.OwnedIndex 14959522542434012195

MojoGrimoire.Elab.OwnedIndex.matchesOf 5505551840058673304

MojoGrimoire.Elab.OwnedIndex.Correct 5268198009723028213

MojoGrimoire.Elab.OwnedIndex.append 11225618468676976277

MojoGrimoire.Elab.OwnedIndex.Correct.append 15183664470451023107

MojoGrimoire.Elab.OwnedIndex.build 4391080952231148423

MojoGrimoire.Elab.OwnedIndex.build_correct 12008207276158460965

MojoGrimoire.Elab.OwnedIndex.merge 12775048202032068059

MojoGrimoire.Elab.OwnedIndex.merge_filter 16415839295509519373

MojoGrimoire.Elab.OwnedIndex.positions 15404597412993335325

MojoGrimoire.Elab.OwnedIndex.Correct.positions 17214738464765966726

MojoGrimoire.Elab.OwnedIndex.restore 12019669661707224506

MojoGrimoire.Elab.OwnedIndex.restore_value 13153521591356210242

MojoGrimoire.Elab.OwnedIndex.select 4073503629147518357

MojoGrimoire.Elab.OwnedIndex.Correct.select 6937758865583829734

MojoGrimoire.Elab.OwnedIndex.select_build 7125125417851294311

MojoGrimoire.Elab.OwnedIndex.contains 13982736102302986642

MojoGrimoire.Elab.OwnedIndex.Correct.contains 2668749772481920053

MojoGrimoire.Elab.OwnedIndex.extend 12394255386197739151

MojoGrimoire.Elab.OwnedIndex.Correct.extend 17638006940845033781

MojoGrimoire.Elab.OwnedIndex.statements 3885605552250499186

MojoGrimoire.Elab.OwnedIndex.statements_value 269398491073963557

MojoGrimoire.Elab.OwnedIndex.emit 7824870954407355326

MojoGrimoire.Elab.OwnedIndex.drops 13957703607739077958

MojoGrimoire.Elab.OwnedIndex.Correct.drops 4932554978802555164
```
