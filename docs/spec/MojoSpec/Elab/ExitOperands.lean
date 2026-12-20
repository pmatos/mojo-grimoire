import VersoManual
import MojoGrimoire.Elab.ExitOperands
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.ExitOperands`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Operands at a loop exit: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.indexMoves_exits MojoGrimoire.Elab.moves_exits MojoGrimoire.Elab.movesList_exits MojoGrimoire.Elab.movesStmt_exits MojoGrimoire.Elab.dying_exits MojoGrimoire.Elab.mustWrite_exits MojoGrimoire.Elab.mustWriteBlock_exits
*Theorem.* A move transfers the same slots under any choice of loop
destinations. For fixed slots live after a simple statement, the same
slots die there. The slots a statement or block assigns on every path
are independent of the destinations as well.
:::

:::readable MojoGrimoire.Elab.Ctx.withExits MojoGrimoire.Elab.withExits_sl MojoGrimoire.Elab.withExits_prog MojoGrimoire.Elab.inTurn_exits MojoGrimoire.Elab.valueOf_exits MojoGrimoire.Elab.plain_exits MojoGrimoire.Elab.slots_exits MojoGrimoire.Elab.placeSlots_exits MojoGrimoire.Elab.argSlots_exits MojoGrimoire.Elab.transferredArgs_exits MojoGrimoire.Elab.consumedIn_exits MojoGrimoire.Elab.consumedList_exits MojoGrimoire.Elab.consumedIndex_exits MojoGrimoire.Elab.transferredIn_exits MojoGrimoire.Elab.partlyMoved_exits
*Definition.* Changing the destinations of `break` and `continue`
keeps the same program and changes only the two lists of live slots in
scope, so the same literals are built in their turn. A receiver or argument passed by transfer consumes the same slots.
The same variables may have a part moved out.
:::

:::readable MojoGrimoire.Elab.locOperand_exits MojoGrimoire.Elab.loadPlaces_exits MojoGrimoire.Elab.literalReads_exits MojoGrimoire.Elab.lateUses_exits MojoGrimoire.Elab.directOf_exits MojoGrimoire.Elab.directArgs_exits MojoGrimoire.Elab.placeUses_exits MojoGrimoire.Elab.opKeep_exits MojoGrimoire.Elab.getterKeeps_exits MojoGrimoire.Elab.loadUses_exits MojoGrimoire.Elab.mutHeld_exits MojoGrimoire.Elab.rereads_exits MojoGrimoire.Elab.rereadIndices_exits MojoGrimoire.Elab.rereadsList_exits MojoGrimoire.Elab.backReads_exits
*Theorem.* The places an operand names, the slots it reads directly,
and the slots it keeps until it is read are independent of both loop
destinations. This includes the element places of a literal, the
arguments of a subscript read late and what one passed `mut` reads.
:::

```pins
MojoGrimoire.Elab.indexMoves_exits 10371112590921086333

MojoGrimoire.Elab.moves_exits 15048277108858947

MojoGrimoire.Elab.movesList_exits 7658352736584296368

MojoGrimoire.Elab.movesStmt_exits 10166438535043886993

MojoGrimoire.Elab.dying_exits 16990562231693582363

MojoGrimoire.Elab.mustWrite_exits 15991346644522187100

MojoGrimoire.Elab.mustWriteBlock_exits 10923605262089654581

MojoGrimoire.Elab.Ctx.withExits 16759818872553650927

MojoGrimoire.Elab.withExits_sl 8669261498026498001

MojoGrimoire.Elab.withExits_prog 6227222107311007702

MojoGrimoire.Elab.placeSlots_exits 360739184988123474

MojoGrimoire.Elab.transferredArgs_exits 13784194360157435199

MojoGrimoire.Elab.consumedIn_exits 16190298440559255678

MojoGrimoire.Elab.consumedList_exits 3912057767825083671

MojoGrimoire.Elab.consumedIndex_exits 15793559287726277160

MojoGrimoire.Elab.transferredIn_exits 9205645266910353104

MojoGrimoire.Elab.partlyMoved_exits 17347760401807385267

MojoGrimoire.Elab.locOperand_exits 847778055747071105

MojoGrimoire.Elab.loadPlaces_exits 13569943564005578185

MojoGrimoire.Elab.literalReads_exits 2940964032875177197

MojoGrimoire.Elab.directOf_exits 14431085120194222697

MojoGrimoire.Elab.directArgs_exits 10585828521034413147

MojoGrimoire.Elab.placeUses_exits 11862501230143860626

MojoGrimoire.Elab.opKeep_exits 11296543313775720811

MojoGrimoire.Elab.loadUses_exits 14345251209565222995

MojoGrimoire.Elab.inTurn_exits 16612685164058570135

MojoGrimoire.Elab.valueOf_exits 2133517770491591507

MojoGrimoire.Elab.plain_exits 7015447473032319746

MojoGrimoire.Elab.lateUses_exits 1314173087031545999

MojoGrimoire.Elab.getterKeeps_exits 9770149724766332301

MojoGrimoire.Elab.slots_exits 4966977249112727415

MojoGrimoire.Elab.argSlots_exits 13233760368494840422

MojoGrimoire.Elab.mutHeld_exits 285468046676698526

MojoGrimoire.Elab.rereads_exits 12163951199820229673

MojoGrimoire.Elab.rereadIndices_exits 6611306933107386859

MojoGrimoire.Elab.rereadsList_exits 10670568168206868869

MojoGrimoire.Elab.backReads_exits 3004173509739295046
```
