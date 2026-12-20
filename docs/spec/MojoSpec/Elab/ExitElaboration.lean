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

:::readable MojoGrimoire.Elab.opAt_exits MojoGrimoire.Elab.indexExpr_exits MojoGrimoire.Elab.elementDrops_exits MojoGrimoire.Elab.elabExpr_exits MojoGrimoire.Elab.elabOps_exits MojoGrimoire.Elab.elabLate_exits MojoGrimoire.Elab.elabWrapped_exits MojoGrimoire.Elab.elabPlaceSum_exits MojoGrimoire.Elab.elabPlace_exits
*Theorem.* For fixed slots live after an expression, changing the
destinations of `break` and `continue` leaves its explicit form unchanged.
An expression cannot take either exit. This holds for operations, their
operands, and the uses, transfers and drops of a place’s indices, including those read late,
for any fixed schedule of releases after copies, and for the releases due
before each getter of a literal.
:::

:::readable MojoGrimoire.Elab.borrowOf_exits MojoGrimoire.Elab.borrowArgs_exits MojoGrimoire.Elab.buildInPlace_exits MojoGrimoire.Elab.buildPlaces_exits MojoGrimoire.Elab.keptSlots_exits MojoGrimoire.Elab.storedSlots_exits MojoGrimoire.Elab.storeSplit_exits MojoGrimoire.Elab.lateIndexSlots_exits MojoGrimoire.Elab.elabAssign_exits
*Theorem.* An assignment borrows the same places and keeps the same
slots until the store, those of an index read late included. A value built in place still replaces the same
value. All destruction before and after the store stays in the same
order.
:::

:::readable MojoGrimoire.Elab.elabPrintOps_exits MojoGrimoire.Elab.elabPrintArgs_exits MojoGrimoire.Elab.elabReturn_exits
*Theorem.* Changing loop destinations leaves the explicit operands of
`print` and the explicit value of a `return` unchanged.
:::

```pins
MojoGrimoire.Elab.opAt_exits 16690975047154360736

MojoGrimoire.Elab.indexExpr_exits 10761582590065912523

MojoGrimoire.Elab.elementDrops_exits 16991900363120980854

MojoGrimoire.Elab.elabExpr_exits 95585607008571276

MojoGrimoire.Elab.elabOps_exits 3208134868523488683

MojoGrimoire.Elab.elabLate_exits 6558146415656614995

MojoGrimoire.Elab.elabPlaceSum_exits 15581932238913637208

MojoGrimoire.Elab.elabPlace_exits 17086522323656256670

MojoGrimoire.Elab.borrowOf_exits 13755766600963783308

MojoGrimoire.Elab.borrowArgs_exits 5345811060708595929

MojoGrimoire.Elab.buildInPlace_exits 6519185703613364771

MojoGrimoire.Elab.keptSlots_exits 11083341346335861044

MojoGrimoire.Elab.storeSplit_exits 4489504864630884787

MojoGrimoire.Elab.elabAssign_exits 2541687432027255003

MojoGrimoire.Elab.elabPrintOps_exits 9346251955584117697

MojoGrimoire.Elab.elabPrintArgs_exits 8308633826008475265

MojoGrimoire.Elab.elabReturn_exits 221774249693431938

MojoGrimoire.Elab.lateIndexSlots_exits 11076575576532154745

MojoGrimoire.Elab.storedSlots_exits 15389493952740313568

MojoGrimoire.Elab.elabWrapped_exits 15702145448723841416

MojoGrimoire.Elab.buildPlaces_exits 8751127461046237711
```
