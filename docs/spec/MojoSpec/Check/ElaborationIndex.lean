import VersoManual
import MojoGrimoire.Check.ElaborationIndex
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls in indices after elaboration" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.IndexPreservation.index_strip MojoGrimoire.Check.IndexPreservation.indices_strip MojoGrimoire.Check.IndexPreservation.indexAt_strip MojoGrimoire.Check.IndexPreservation.index_eq MojoGrimoire.Check.IndexPreservation.indices_eq MojoGrimoire.Check.IndexPreservation.indexAt_eq
Erasing an expression, an operand list or an indexed place preserves its calls in indices. The expression proof covers both a whole expression and an expression that is already inside an index.
:::

:::readable MojoGrimoire.Check.indexCallBlock_skipEntry
Skipping the entry drop of an `out` result keeps the calls in an index.
:::

:::readable MojoGrimoire.Check.IndexPreservation.NoIndexCalls MojoGrimoire.Check.IndexPreservation.noIndexCalls_union MojoGrimoire.Check.IndexPreservation.noIndexCalls_declared MojoGrimoire.Check.IndexPreservation.noIndexCalls_declaredBlock MojoGrimoire.Check.IndexPreservation.noIndexCalls_flatMap MojoGrimoire.Check.IndexPreservation.noIndexCalls_foldField MojoGrimoire.Check.IndexPreservation.noIndexCalls_partPlace MojoGrimoire.Check.IndexPreservation.noIndexCalls_orderedParts MojoGrimoire.Check.IndexPreservation.noIndexCalls_assignedParts
A list of owned slots contains no indexed calls if each place has that property. Combining two such lists preserves it. Locals declared in a statement or block contribute only variable places.
:::

:::readable MojoGrimoire.Check.IndexPreservation.index_append MojoGrimoire.Check.IndexPreservation.index_drops MojoGrimoire.Check.IndexPreservation.index_dropList MojoGrimoire.Check.IndexPreservation.index_dropsAfter MojoGrimoire.Check.IndexPreservation.index_assign MojoGrimoire.Check.IndexPreservation.index_elabStmt MojoGrimoire.Check.IndexPreservation.index_elabBlockLive MojoGrimoire.Check.IndexPreservation.index_elabBody
Making ownership explicit can insert destructions to the left or right of a statement or on a control-flow edge. Every inserted target comes from the owned slots. These places add no calls in indices, and the original statement and its indices remain visible.
:::

:::readable MojoGrimoire.Check.IndexPreservation.index_tempDecls MojoGrimoire.Check.IndexPreservation.index_withTemps MojoGrimoire.Check.IndexPreservation.index_tempStmt MojoGrimoire.Check.IndexPreservation.index_tempBlock
Blank declarations of temporary cells contain no indices. Filling a temporary preserves the original operand and its indexed calls, including those inside nested branches and loops.
:::

:::readable MojoGrimoire.Check.indexedCalls_elabProgram
Validation checks indices strictly exactly when the source program contains a call in a place index. Making ownership explicit preserves every such expression inside a subscript, branch, loop or declaration. An inserted destruction can only target a named slot or a field of the destructor's receiver, so it introduces no indexed call. This holds for every program, whether or not it is valid.
:::

```pins
MojoGrimoire.Check.IndexPreservation.index_strip 2620216407787730248

MojoGrimoire.Check.IndexPreservation.indices_strip 12146018956327811335

MojoGrimoire.Check.IndexPreservation.indexAt_strip 7314546007281180561

MojoGrimoire.Check.IndexPreservation.index_eq 17914790266224964224

MojoGrimoire.Check.IndexPreservation.indices_eq 14365708203824200023

MojoGrimoire.Check.IndexPreservation.indexAt_eq 10454726843168237594

MojoGrimoire.Check.indexCallBlock_skipEntry 16882984378286062276

MojoGrimoire.Check.IndexPreservation.NoIndexCalls 2193283895532155175

MojoGrimoire.Check.IndexPreservation.noIndexCalls_union 11114914541780170564

MojoGrimoire.Check.IndexPreservation.noIndexCalls_declared 9438240741005977640

MojoGrimoire.Check.IndexPreservation.noIndexCalls_declaredBlock 16087043997751418822

MojoGrimoire.Check.IndexPreservation.index_append 3347818518328878035

MojoGrimoire.Check.IndexPreservation.index_drops 1055557346069528021

MojoGrimoire.Check.IndexPreservation.index_dropsAfter 2201155354912906343

MojoGrimoire.Check.IndexPreservation.index_assign 16830205133072802964

MojoGrimoire.Check.IndexPreservation.index_elabStmt 5797243872616060636

MojoGrimoire.Check.IndexPreservation.index_elabBlockLive 7063281946418195744

MojoGrimoire.Check.IndexPreservation.index_elabBody 10655470436431947252

MojoGrimoire.Check.IndexPreservation.index_tempDecls 11588919699638557746

MojoGrimoire.Check.IndexPreservation.index_withTemps 151496121954171230

MojoGrimoire.Check.IndexPreservation.index_tempStmt 13887518308076160998

MojoGrimoire.Check.IndexPreservation.index_tempBlock 2887596251077756213

MojoGrimoire.Check.indexedCalls_elabProgram 11609773802365449819

MojoGrimoire.Check.IndexPreservation.noIndexCalls_flatMap 13961199510267762877

MojoGrimoire.Check.IndexPreservation.noIndexCalls_foldField 2388545335707175026

MojoGrimoire.Check.IndexPreservation.noIndexCalls_partPlace 275593830182007742

MojoGrimoire.Check.IndexPreservation.noIndexCalls_orderedParts 7831225836582826396

MojoGrimoire.Check.IndexPreservation.noIndexCalls_assignedParts 17852006442290087210

MojoGrimoire.Check.IndexPreservation.index_dropList 3399776721410341588
```
