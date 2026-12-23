import VersoManual
import MojoGrimoire.Elab.StripEdges
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.StripEdges`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The ways of an error add only drops: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.edgeOf_elabWrapped MojoGrimoire.Elab.edgeOf_elabExpr
*Lemma: the head stays.* Making the condition of a branch explicit keeps what
it stands for: the way of an error, or an ordinary test.
:::

:::readable MojoGrimoire.Elab.eraseEdges MojoGrimoire.Elab.clearEdges_append MojoGrimoire.Elab.eraseEdges_nil MojoGrimoire.Elab.eraseEdges_append MojoGrimoire.Elab.eraseEdges_cons MojoGrimoire.Elab.eraseEdges_simple MojoGrimoire.Elab.eraseEdges_of_drops MojoGrimoire.Elab.eraseEdges_drops MojoGrimoire.Elab.eraseEdges_dropGroups MojoGrimoire.Elab.eraseEdges_dropsAfter MojoGrimoire.Elab.eraseEdges_if MojoGrimoire.Elab.eraseEdges_while MojoGrimoire.Elab.eraseEdges_way
*Definition and lemma: erasing the ways of errors.* Take out the branches
that stand for the ways of errors, and then erase what destruction added. A
block is erased statement by statement, a list of drops and the branch of an
error leave nothing, and any other branch or loop has its blocks erased.
:::

:::readable MojoGrimoire.Elab.eraseEdges_spareFor MojoGrimoire.Elab.eraseEdges_map_spareFor MojoGrimoire.Elab.eraseEdges_wayCopies
*Lemma: handlers and cleanups.* Sparing what a cleanup still needs and the copies of a cleanup for each way
out both erase to the block that they come from.
:::

:::readable MojoGrimoire.Elab.elabBlockLive_cons MojoGrimoire.Elab.eraseEdges_edge MojoGrimoire.Elab.eraseEdges_ways MojoGrimoire.Elab.edgesOf_ways MojoGrimoire.Elab.edgeStmt_simple MojoGrimoire.Elab.bareDecl_edgeStmt MojoGrimoire.Elab.eraseEdges_elabSimple MojoGrimoire.Elab.eraseEdges_elabStmt MojoGrimoire.Elab.eraseEdges_elabBlock
*Lemma: the explicit form.* A block with the ways of its errors, once explicit,
erases to the block without them. The proof is by mutual induction on
statements and blocks: a branch for an error leaves only drops, before
or after its statement.
:::

:::readable MojoGrimoire.Elab.stripBlock_storedLast MojoGrimoire.Elab.stripStmt_settle MojoGrimoire.Elab.stripBlock_settle MojoGrimoire.Elab.stripBlock_withEdges
*Theorem.* Moving the end of a stored value after the others moves only drops.
So a body whose ends are found with the ways of errors erases to the body.
:::

```pins
MojoGrimoire.Elab.edgeOf_elabWrapped 16738338065319979914

MojoGrimoire.Elab.edgeOf_elabExpr 10633970233308154683

MojoGrimoire.Elab.eraseEdges 13491072523794378594

MojoGrimoire.Elab.clearEdges_append 601221776282943917

MojoGrimoire.Elab.eraseEdges_cons 3707368517106597844

MojoGrimoire.Elab.eraseEdges_simple 12918209577238128707

MojoGrimoire.Elab.eraseEdges_of_drops 16500014585835040576

MojoGrimoire.Elab.eraseEdges_if 10498709688347553155

MojoGrimoire.Elab.eraseEdges_while 7753953184507684653

MojoGrimoire.Elab.eraseEdges_way 6051524845686038797

MojoGrimoire.Elab.eraseEdges_spareFor 11080957043751816857

MojoGrimoire.Elab.eraseEdges_map_spareFor 9740696703547966082

MojoGrimoire.Elab.eraseEdges_wayCopies 4631319867327438321

MojoGrimoire.Elab.elabBlockLive_cons 2292654525506653763

MojoGrimoire.Elab.eraseEdges_edge 1950026326372717934

MojoGrimoire.Elab.eraseEdges_ways 15852455212865781683

MojoGrimoire.Elab.edgesOf_ways 17242927582132994670

MojoGrimoire.Elab.edgeStmt_simple 8359193175066752840

MojoGrimoire.Elab.bareDecl_edgeStmt 15270744309240192949

MojoGrimoire.Elab.eraseEdges_elabSimple 1681421827879529562

MojoGrimoire.Elab.eraseEdges_elabStmt 3570874478216316055

MojoGrimoire.Elab.eraseEdges_elabBlock 9381008467312141368

MojoGrimoire.Elab.stripBlock_storedLast 4960734138260720445

MojoGrimoire.Elab.stripStmt_settle 2087146883268324138

MojoGrimoire.Elab.stripBlock_settle 11407495558101505168

MojoGrimoire.Elab.stripBlock_withEdges 14405550097030991217

MojoGrimoire.Elab.eraseEdges_nil 5600009293472944455

MojoGrimoire.Elab.eraseEdges_append 3626329653285682151

MojoGrimoire.Elab.eraseEdges_drops 5304933105245052375

MojoGrimoire.Elab.eraseEdges_dropGroups 7769137484186508173

MojoGrimoire.Elab.eraseEdges_dropsAfter 5941742519334343008
```
