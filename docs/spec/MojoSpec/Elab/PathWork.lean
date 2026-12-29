import VersoManual
import MojoGrimoire.Elab.PathWork
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.PathWork`
(ADR-2026-11-15-2030).
-/

#doc (Manual) "Counting paths out of loops and cases" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.PathWork.seek MojoGrimoire.Elab.PathWork.seek_value MojoGrimoire.Elab.PathWork.intersect MojoGrimoire.Elab.PathWork.intersect_value MojoGrimoire.Elab.PathWork.common MojoGrimoire.Elab.PathWork.common_value
*Definition of common writes.* Keep the writes of the first arm that also
occur in the second, in the order of the first, repetitions included.
For each entry in the first arm, look among the entries already seen in
the second. On a miss, continue down the second arm just through the
first match, remembering the entries visited. Each first-arm entry
costs one visit and one lookup. Each second-arm entry reached costs
one visit, one comparison and one insertion. An empty arm settles
the question immediately.
:::

:::readable MojoGrimoire.Elab.PathWork.Parts MojoGrimoire.Elab.PathWork.Parts.find MojoGrimoire.Elab.PathWork.Parts.put MojoGrimoire.Elab.PathWork.Parts.find_put
*Theorem about assigned parts.* Adding a part makes it a member and
leaves the answers for every other part unchanged. Store a single
part directly. A second distinct part puts both in a hash set. Each
nonempty search costs one comparison or one table lookup. Count each
table insertion once, including the two when the set is first built.
Parts with the same root and fields still need exact equality.
:::

:::readable MojoGrimoire.Elab.PathWork.compact MojoGrimoire.Elab.PathWork.compact_mem MojoGrimoire.Elab.PathWork.Summary MojoGrimoire.Elab.PathWork.Represents
*Definition of a summary.* A branch needs to know which slots each arm
writes. Repeated writes to the same slot in the result of a compound
statement can be counted once before joining another branch. This costs
one visit, one insertion and one visit to count the length per entry,
then one visit per distinct slot. A list of at most one slot needs no
such work.

A question about retention needs only proper parts. If a block can
reach its end, a part already guaranteed to be written beyond that end
can be omitted from this index. A return cuts off that guarantee.
:::

:::readable MojoGrimoire.Elab.PathWork.extend MojoGrimoire.Elab.PathWork.extend_mem MojoGrimoire.Elab.PathWork.step MojoGrimoire.Elab.PathWork.step_mem
*Theorem.* Extending the list and the index together preserves their
answers. Visit each new write once. Look up a proper part in the index
before asking the enclosing block. A store to `x` may replace many
different fields at once. Each gets its own entry without searching
through the other fields. Repeated stores to `x.a` need only one entry.
:::

:::readable MojoGrimoire.Elab.PathWork.add MojoGrimoire.Elab.PathWork.add_value MojoGrimoire.Elab.PathWork.both MojoGrimoire.Elab.PathWork.both_value
*Definition: ways out.* Along a way out, add the current writes before
the later ones and omit later writes already present. Where two ways
out meet, keep their common writes. A path that starts the loop again
leaves the choice to the other path. This differs from a way out that
writes nothing, which makes the list of common writes empty.
:::

:::readable MojoGrimoire.Elab.PathWork.visit MojoGrimoire.Elab.PathWork.walk MojoGrimoire.Elab.PathWork.visit_value MojoGrimoire.Elab.PathWork.walk_value MojoGrimoire.Elab.PathWork.stmt MojoGrimoire.Elab.PathWork.block MojoGrimoire.Elab.PathWork.stmt_value MojoGrimoire.Elab.PathWork.block_value
*Theorem: counted paths.* Count each statement visited on a search for
writes on every path out, including the statements reached through an
inner loop or after the failure of a case. The search gives exactly the
same ordered writes as the path rules for the statement or block.
This holds for any choice of how to find the writes of an assignment.
A search on its own uses direct selection. A search inside a body
can share the selection used for all its other assignments.
:::

```pins
MojoGrimoire.Elab.PathWork.seek 5832623442529759713

MojoGrimoire.Elab.PathWork.seek_value 12223329556204887950

MojoGrimoire.Elab.PathWork.intersect 6189518350927506093

MojoGrimoire.Elab.PathWork.intersect_value 5988014678265856600

MojoGrimoire.Elab.PathWork.common 8616882684837910297

MojoGrimoire.Elab.PathWork.common_value 10768859374511389725

MojoGrimoire.Elab.PathWork.compact 12097701529734534657

MojoGrimoire.Elab.PathWork.compact_mem 14023701642190544874

MojoGrimoire.Elab.PathWork.Summary 8130784646109162195

MojoGrimoire.Elab.PathWork.Represents 14230707226229221077

MojoGrimoire.Elab.PathWork.extend 735765563652180862

MojoGrimoire.Elab.PathWork.extend_mem 5031622566359199040

MojoGrimoire.Elab.PathWork.step 12894666332260476560

MojoGrimoire.Elab.PathWork.step_mem 8028358595527721774

MojoGrimoire.Elab.PathWork.add 2735890068239400560

MojoGrimoire.Elab.PathWork.add_value 1319913130314620101

MojoGrimoire.Elab.PathWork.both 9424075209331672596

MojoGrimoire.Elab.PathWork.both_value 9443397541029184392

MojoGrimoire.Elab.PathWork.stmt 16329789876529310070

MojoGrimoire.Elab.PathWork.block 1047936600714447888

MojoGrimoire.Elab.PathWork.stmt_value 5716613834799716149

MojoGrimoire.Elab.PathWork.block_value 11765001233385073525

MojoGrimoire.Elab.PathWork.Parts 159461502420697937

MojoGrimoire.Elab.PathWork.Parts.find 5350340980197157306

MojoGrimoire.Elab.PathWork.Parts.put 12443002163474810102

MojoGrimoire.Elab.PathWork.Parts.find_put 3648687827804327661

MojoGrimoire.Elab.PathWork.visit 11951745150636561062

MojoGrimoire.Elab.PathWork.walk 17619412472993802672

MojoGrimoire.Elab.PathWork.visit_value 1895312940333346630

MojoGrimoire.Elab.PathWork.walk_value 9932898585970030239
```
