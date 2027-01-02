import VersoManual
import MojoGrimoire.Elab.ExitElaboration
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.ExitElaboration`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Operations at a loop exit: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.givenLast_exits MojoGrimoire.Elab.opAt_exits MojoGrimoire.Elab.indexExpr_exits MojoGrimoire.Elab.referents_exits MojoGrimoire.Elab.elementDrops_exits MojoGrimoire.Elab.elabExpr_exits MojoGrimoire.Elab.elabOps_exits MojoGrimoire.Elab.elabLate_exits MojoGrimoire.Elab.elabWrapped_exits MojoGrimoire.Elab.elabPlaceSum_exits MojoGrimoire.Elab.elabPlace_exits
*Theorem.* For fixed slots live after an expression, changing the
destinations of `break` and `continue` leaves its explicit form unchanged.
An expression cannot take either exit. This holds for operations, their
operands, and the uses, transfers and drops of a place’s indices, including those read late,
for any fixed schedule of releases after copies, and for the releases due
before each getter of a literal.
:::

:::readable MojoGrimoire.Elab.borrowOf_exits MojoGrimoire.Elab.borrowArgs_exits MojoGrimoire.Elab.copiedReferent_exits MojoGrimoire.Elab.diesFirst_exits MojoGrimoire.Elab.buildInPlace_exits MojoGrimoire.Elab.buildPlaces_exits MojoGrimoire.Elab.keptSlots_exits MojoGrimoire.Elab.storedSlots_exits MojoGrimoire.Elab.mayRefer_exits MojoGrimoire.Elab.copiesLast_exits MojoGrimoire.Elab.stored_exits MojoGrimoire.Elab.bound_exits MojoGrimoire.Elab.replacesField_exits MojoGrimoire.Elab.storeSplit_exits MojoGrimoire.Elab.lateIndexSlots_exits MojoGrimoire.Elab.elabAssignWith_exits
*Theorem.* For given old values that must outlive its value, an assignment
borrows the same places and keeps the same slots until the store, those of an
index read late included. A value built in place still replaces the same
value, and a reference that the value gives may refer to the same places. The store makes the same bit copies last,
and a binding copies nothing in either case.
All destruction before and after the store stays in the same
order.
:::

:::readable MojoGrimoire.Elab.elabPrintOps_exits MojoGrimoire.Elab.elabPrintArgs_exits
*Theorem.* Changing loop destinations leaves the explicit operands of
`print` unchanged.
:::

```pins
MojoGrimoire.Elab.opAt_exits 1118314624147292686

MojoGrimoire.Elab.indexExpr_exits 8789650324786277359

MojoGrimoire.Elab.elementDrops_exits 2225039469674343014

MojoGrimoire.Elab.elabExpr_exits 12669088173335250259

MojoGrimoire.Elab.elabOps_exits 5062219686205911745

MojoGrimoire.Elab.elabLate_exits 11142230064078397405

MojoGrimoire.Elab.elabPlaceSum_exits 11697657602173879105

MojoGrimoire.Elab.elabPlace_exits 14001677539352764553

MojoGrimoire.Elab.borrowOf_exits 2848147449319097443

MojoGrimoire.Elab.borrowArgs_exits 623815989599181525

MojoGrimoire.Elab.buildInPlace_exits 2160543478541358468

MojoGrimoire.Elab.keptSlots_exits 5661049497405741796

MojoGrimoire.Elab.storeSplit_exits 2823038805663323935

MojoGrimoire.Elab.elabAssignWith_exits 13361828895873509402

MojoGrimoire.Elab.elabPrintOps_exits 8441872616626150891

MojoGrimoire.Elab.elabPrintArgs_exits 105661866155763438

MojoGrimoire.Elab.lateIndexSlots_exits 8472533649852674897

MojoGrimoire.Elab.storedSlots_exits 9258584077149176462

MojoGrimoire.Elab.elabWrapped_exits 4527612621123748749

MojoGrimoire.Elab.buildPlaces_exits 17856030160108559244

MojoGrimoire.Elab.copiedReferent_exits 8353806011865149974

MojoGrimoire.Elab.diesFirst_exits 15031782101641846075

MojoGrimoire.Elab.mayRefer_exits 9243868528007639309

MojoGrimoire.Elab.replacesField_exits 18341955403170436744

MojoGrimoire.Elab.copiesLast_exits 6695097826120800492

MojoGrimoire.Elab.stored_exits 6561285207932833011

MojoGrimoire.Elab.bound_exits 888233517883410422

MojoGrimoire.Elab.givenLast_exits 15854803614926033487

MojoGrimoire.Elab.referents_exits 15015394056954856824
```
