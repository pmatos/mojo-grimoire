import VersoManual
import MojoGrimoire.Check.ElaborationIndex
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls in indices after elaboration" =>

:::moduleDocs (fingerprint := "17716141280860376836")
:::

:::readable MojoGrimoire.Check.IndexPreservation.index_strip MojoGrimoire.Check.IndexPreservation.indices_strip MojoGrimoire.Check.IndexPreservation.indexAt_strip MojoGrimoire.Check.IndexPreservation.index_eq MojoGrimoire.Check.IndexPreservation.indices_eq MojoGrimoire.Check.IndexPreservation.indexAt_eq (fingerprint := "1383030064799866200")
Erasing an expression, an operand list or an indexed place preserves its calls in indices. The expression proof covers both a whole expression and an expression that is already inside an index.
:::

:::readable MojoGrimoire.Check.indexCallBlock_skipEntry (fingerprint := "16882984378286062276")
Skipping the entry drop of an `out` result keeps the calls in an index.
:::

:::readable MojoGrimoire.Check.IndexPreservation.NoIndexCalls MojoGrimoire.Check.IndexPreservation.noIndexCalls_union MojoGrimoire.Check.IndexPreservation.noIndexCalls_declared MojoGrimoire.Check.IndexPreservation.noIndexCalls_declaredBlock MojoGrimoire.Check.IndexPreservation.noIndexCalls_flatMap MojoGrimoire.Check.IndexPreservation.noIndexCalls_foldField MojoGrimoire.Check.IndexPreservation.noIndexCalls_partPlace MojoGrimoire.Check.IndexPreservation.noIndexCalls_orderedParts MojoGrimoire.Check.IndexPreservation.noIndexCalls_assignedParts (fingerprint := "8534852619126178914")
A list of owned slots contains no indexed calls if each place has that property. Combining two such lists preserves it. Locals declared in a statement or block contribute only variable places.
:::

:::readable MojoGrimoire.Check.IndexPreservation.index_append MojoGrimoire.Check.IndexPreservation.index_drops MojoGrimoire.Check.IndexPreservation.index_dropList MojoGrimoire.Check.IndexPreservation.index_dropsAfter MojoGrimoire.Check.IndexPreservation.index_assign MojoGrimoire.Check.IndexPreservation.index_elabStmt MojoGrimoire.Check.IndexPreservation.index_elabBlockLive MojoGrimoire.Check.IndexPreservation.index_elabBody (fingerprint := "598166282020949506")
Making ownership explicit can insert destructions to the left or right of a statement or on a control-flow edge. Every inserted target comes from the owned slots. These places add no calls in indices, and the original statement and its indices remain visible.
:::

:::readable MojoGrimoire.Check.IndexPreservation.index_tempDecls MojoGrimoire.Check.IndexPreservation.index_withTemps MojoGrimoire.Check.IndexPreservation.index_tempStmt MojoGrimoire.Check.IndexPreservation.index_tempBlock (fingerprint := "4909329367561306808")
Blank declarations of temporary cells contain no indices. Filling a temporary preserves the original operand and its indexed calls, including those inside nested branches and loops.
:::

:::readable MojoGrimoire.Check.indexedCalls_elabProgram (fingerprint := "11609773802365449819")
Validation checks indices strictly exactly when the source program contains a call in a place index. Making ownership explicit preserves every such expression inside a subscript, branch, loop or declaration. An inserted destruction can only target a named slot or a field of the destructor's receiver, so it introduces no indexed call. This holds for every program, whether or not it is valid.
:::
