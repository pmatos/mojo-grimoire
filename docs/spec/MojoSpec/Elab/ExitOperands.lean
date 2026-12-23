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

:::readable MojoGrimoire.Elab.Ctx.withExits MojoGrimoire.Elab.withExits_sl MojoGrimoire.Elab.withExits_prog MojoGrimoire.Elab.inTurn_exits MojoGrimoire.Elab.valueOf_exits MojoGrimoire.Elab.plain_exits MojoGrimoire.Elab.slots_exits MojoGrimoire.Elab.placeSlots_exits MojoGrimoire.Elab.argSlots_exits MojoGrimoire.Elab.transferredArgs_exits MojoGrimoire.Elab.literalMoved_exits MojoGrimoire.Elab.consumedIn_exits MojoGrimoire.Elab.consumedList_exits MojoGrimoire.Elab.consumedIndex_exits MojoGrimoire.Elab.transferredIn_exits MojoGrimoire.Elab.partlyMoved_exits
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
MojoGrimoire.Elab.indexMoves_exits 7141453030904644747

MojoGrimoire.Elab.moves_exits 5981967926630607848

MojoGrimoire.Elab.movesList_exits 6969059636859522016

MojoGrimoire.Elab.movesStmt_exits 13001758590478416426

MojoGrimoire.Elab.dying_exits 1894744508431518108

MojoGrimoire.Elab.mustWrite_exits 6847386384900885303

MojoGrimoire.Elab.mustWriteBlock_exits 13912742551357080861

MojoGrimoire.Elab.Ctx.withExits 15866949680796037010

MojoGrimoire.Elab.withExits_sl 14264330903606041457

MojoGrimoire.Elab.withExits_prog 12401831574830711625

MojoGrimoire.Elab.placeSlots_exits 17720487250134426621

MojoGrimoire.Elab.transferredArgs_exits 4520664124725094664

MojoGrimoire.Elab.consumedIn_exits 2384613397899046263

MojoGrimoire.Elab.consumedList_exits 10959617055217219163

MojoGrimoire.Elab.consumedIndex_exits 16112176416997677107

MojoGrimoire.Elab.transferredIn_exits 16902102150317209726

MojoGrimoire.Elab.partlyMoved_exits 3011239943923946890

MojoGrimoire.Elab.locOperand_exits 18383565661646915205

MojoGrimoire.Elab.loadPlaces_exits 3175597283175827126

MojoGrimoire.Elab.literalReads_exits 14834603473460678876

MojoGrimoire.Elab.directOf_exits 12607564864014833910

MojoGrimoire.Elab.directArgs_exits 17417990645420734630

MojoGrimoire.Elab.placeUses_exits 1571999012556906638

MojoGrimoire.Elab.opKeep_exits 10729324331917815754

MojoGrimoire.Elab.loadUses_exits 17307629075156443090

MojoGrimoire.Elab.inTurn_exits 3289982865832862320

MojoGrimoire.Elab.valueOf_exits 13891672794812276877

MojoGrimoire.Elab.plain_exits 14522569442783114386

MojoGrimoire.Elab.lateUses_exits 16946595504506636028

MojoGrimoire.Elab.getterKeeps_exits 43301417635194292

MojoGrimoire.Elab.slots_exits 14183664228276604930

MojoGrimoire.Elab.argSlots_exits 3585933514779443060

MojoGrimoire.Elab.mutHeld_exits 11410244157064045206

MojoGrimoire.Elab.rereads_exits 11133684868170468581

MojoGrimoire.Elab.rereadIndices_exits 11238540596524119595

MojoGrimoire.Elab.rereadsList_exits 10149186649701466768

MojoGrimoire.Elab.backReads_exits 17899474761267594423

MojoGrimoire.Elab.literalMoved_exits 17276611785593678324
```
