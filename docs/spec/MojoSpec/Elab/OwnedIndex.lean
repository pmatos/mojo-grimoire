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

:::readable MojoGrimoire.Elab.OwnedIndex MojoGrimoire.Elab.OwnedIndex.matchesOf MojoGrimoire.Elab.OwnedIndex.Correct
*Definition.* An index pairs a tree of paths with the next free position.
An exact lookup tests the entire place at its path, distinguishing
even `xs[0]` from `xs[1]`. In a correct index, the next position is
the number of owned slots. Each lookup gives exactly the occurrences
of its place or, for a request for proper parts, exactly the positions
strictly below it, from the last position to the first.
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
For a list of requests, divide it in half and combine the two
selections. This gives exactly the positions satisfying at least one
request in decreasing order, for either kind of lookup.
:::

:::readable MojoGrimoire.Elab.OwnedIndex.restore MojoGrimoire.Elab.OwnedIndex.restore_value MojoGrimoire.Elab.OwnedIndex.collect MojoGrimoire.Elab.OwnedIndex.Correct.collect
Read the selected places in the opposite order and forget their
positions. This gives the selected slots in destruction order.
:::

:::readable MojoGrimoire.Elab.OwnedIndex.distinctPaths MojoGrimoire.Elab.OwnedIndex.distinctPaths_seen MojoGrimoire.Elab.OwnedIndex.distinctPaths_any MojoGrimoire.Elab.OwnedIndex.request MojoGrimoire.Elab.OwnedIndex.Correct.request
*Theorem.* In a list of three or more requests, compare each with
the next request at the same path. For proper parts either request
suffices. For exact places the requests must also name the same
place. Omitting a repeated request this way preserves the selection.
:::

:::readable MojoGrimoire.Elab.OwnedIndex.select MojoGrimoire.Elab.OwnedIndex.Correct.select MojoGrimoire.Elab.OwnedIndex.select_build MojoGrimoire.Elab.OwnedIndex.under MojoGrimoire.Elab.OwnedIndex.Correct.under
*Theorem.* Exact selection filters the owned slots by membership in
the request. Selection of proper parts keeps each occurrence strictly
below any requested place. Requesting the parts of both `x` and `x.a`
selects each occurrence of `x.a.b` once. It also selects `x.a` as a
part of `x`.
:::

:::readable MojoGrimoire.Elab.OwnedIndex.contains MojoGrimoire.Elab.OwnedIndex.Correct.contains MojoGrimoire.Elab.OwnedIndex.extend MojoGrimoire.Elab.OwnedIndex.Correct.extend
*Theorem.* A membership test may stop at the first matching place.
When a subscript adds temporaries, test each against the original
slots, then append all the fresh occurrences in order. The resulting
index is correct for the union, even if a temporary occurs twice.
:::

:::readable MojoGrimoire.Elab.OwnedIndex.append_parent MojoGrimoire.Elab.OwnedIndex.holds MojoGrimoire.Elab.OwnedIndex.outer MojoGrimoire.Elab.OwnedIndex.outer_value
*Theorem.* Removing the selected slots that are proper parts of
selected slots leaves exactly the outermost ones. Look for an
enclosing slot among both the original and the appended slots.
Only a proper prefix counts, so two occurrences at the same path
both survive in the absence of an enclosing slot. For at most two
slots the paths can be compared directly.
:::

:::readable MojoGrimoire.Elab.OwnedIndex.statements MojoGrimoire.Elab.OwnedIndex.statements_value MojoGrimoire.Elab.OwnedIndex.emit MojoGrimoire.Elab.OwnedIndex.drops MojoGrimoire.Elab.OwnedIndex.Correct.drops
*Theorem.* Discard any selected part held by another selected slot.
For every slot left, choose `dropIfPresent` if destruction depends on
its presence and `drop` otherwise. This gives the same statements,
in the same order, as filtering the owned slots first.
:::

Work counts place steps, reversal of retained fields, visits to
path components, UTF-8 bytes, digits, end markers, edges,
occurrences, requests and list cells at each split. It also
counts position comparisons, restoration of slot order, removal of
held parts and each emitted statement. Selecting `x.a` or its parts
skips the occurrences of its sibling `x.b`.

```pins
MojoGrimoire.Elab.OwnedIndex 14959522542434012195

MojoGrimoire.Elab.OwnedIndex.matchesOf 7490104621427280724

MojoGrimoire.Elab.OwnedIndex.Correct 1873799781576327193

MojoGrimoire.Elab.OwnedIndex.append 7215221382235904842

MojoGrimoire.Elab.OwnedIndex.Correct.append 15183664470451023107

MojoGrimoire.Elab.OwnedIndex.build 3217623990927202704

MojoGrimoire.Elab.OwnedIndex.build_correct 12008207276158460965

MojoGrimoire.Elab.OwnedIndex.merge 12775048202032068059

MojoGrimoire.Elab.OwnedIndex.merge_filter 16415839295509519373

MojoGrimoire.Elab.OwnedIndex.positions 31868650160258400

MojoGrimoire.Elab.OwnedIndex.Correct.positions 16611516668540626130

MojoGrimoire.Elab.OwnedIndex.restore 12019669661707224506

MojoGrimoire.Elab.OwnedIndex.restore_value 13153521591356210242

MojoGrimoire.Elab.OwnedIndex.collect 940315874301719077

MojoGrimoire.Elab.OwnedIndex.Correct.collect 11886261640672576118

MojoGrimoire.Elab.OwnedIndex.distinctPaths 1299078751376177704

MojoGrimoire.Elab.OwnedIndex.distinctPaths_seen 16464733029450633885

MojoGrimoire.Elab.OwnedIndex.distinctPaths_any 8415041990999754978

MojoGrimoire.Elab.OwnedIndex.request 5955190306749390966

MojoGrimoire.Elab.OwnedIndex.Correct.request 9179486375970083006

MojoGrimoire.Elab.OwnedIndex.select 15071772543268050434

MojoGrimoire.Elab.OwnedIndex.Correct.select 6937758865583829734

MojoGrimoire.Elab.OwnedIndex.select_build 7125125417851294311

MojoGrimoire.Elab.OwnedIndex.under 6051086338478826042

MojoGrimoire.Elab.OwnedIndex.Correct.under 9699477227350307274

MojoGrimoire.Elab.OwnedIndex.contains 1529055856599044931

MojoGrimoire.Elab.OwnedIndex.Correct.contains 2668749772481920053

MojoGrimoire.Elab.OwnedIndex.extend 12394255386197739151

MojoGrimoire.Elab.OwnedIndex.Correct.extend 17638006940845033781

MojoGrimoire.Elab.OwnedIndex.append_parent 10128210091009245825

MojoGrimoire.Elab.OwnedIndex.holds 11416809806924908819

MojoGrimoire.Elab.OwnedIndex.outer 3671461821321440540

MojoGrimoire.Elab.OwnedIndex.outer_value 11436501908540927087

MojoGrimoire.Elab.OwnedIndex.statements 3885605552250499186

MojoGrimoire.Elab.OwnedIndex.statements_value 269398491073963557

MojoGrimoire.Elab.OwnedIndex.emit 18085603539810192180

MojoGrimoire.Elab.OwnedIndex.drops 13957703607739077958

MojoGrimoire.Elab.OwnedIndex.Correct.drops 4932554978802555164
```
