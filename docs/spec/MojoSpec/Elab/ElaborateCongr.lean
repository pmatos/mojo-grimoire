import VersoManual
import MojoGrimoire.Elab.ElaborateCongr
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.ElaborateCongr`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Only which slots are live: readable blocks" =>

:::moduleDocs
:::

Making destruction explicit reads the slots live after an expression or a
statement only to ask whether a slot is among them, or to keep those of a
fixed list that are. So lists of the same slots in another order give the
same explicit form.

:::readable MojoGrimoire.Elab.opDrops_congr MojoGrimoire.Elab.indexEarly_congr MojoGrimoire.Elab.indexExpr_congr MojoGrimoire.Elab.referents_congr MojoGrimoire.Elab.indexEarlyOf_congr
*Theorem: operations.* What an operation destroys, and what its index
releases, depend only on which slots are live once it is done.
:::

:::readable MojoGrimoire.Elab.live_congr MojoGrimoire.Elab.elabExpr_congr MojoGrimoire.Elab.elabOps_congr MojoGrimoire.Elab.elabLate_congr MojoGrimoire.Elab.elabWrapped_congr MojoGrimoire.Elab.elabPlaceSum_congr MojoGrimoire.Elab.elabPlace_congr
*Theorem: expressions.* The explicit form of an expression, of operands,
of an operand read late and of a place depends only on which slots are
live once they are evaluated, and on which are held while they are.
For operands this holds in any order of their reads, with the same releases supplied for earlier copies.
:::

:::readable MojoGrimoire.Elab.dying_congr MojoGrimoire.Elab.retained_congr MojoGrimoire.Elab.drops_congr MojoGrimoire.Elab.dropsAfter_congr MojoGrimoire.Elab.elabPrintOps_congr MojoGrimoire.Elab.elabPrintArgs_congr MojoGrimoire.Elab.elabAssign_congr
*Theorem: statements.* The slots that die at a statement, the parts it
leaves in place, the drops that follow it, the operands of `print` and an
assignment depend only on which slots are live after it.
:::

```pins
MojoGrimoire.Elab.opDrops_congr 4844552319485491807

MojoGrimoire.Elab.indexEarly_congr 13974512671354319391

MojoGrimoire.Elab.indexExpr_congr 7447236104971718188

MojoGrimoire.Elab.elabExpr_congr 13354127394088334796

MojoGrimoire.Elab.elabOps_congr 11651260102026170131

MojoGrimoire.Elab.elabLate_congr 15765156398818870453

MojoGrimoire.Elab.elabPlace_congr 12809579094057095750

MojoGrimoire.Elab.dying_congr 2534124600136389901

MojoGrimoire.Elab.retained_congr 3992301214910760422

MojoGrimoire.Elab.drops_congr 18001941287928382220

MojoGrimoire.Elab.dropsAfter_congr 16369995225645991048

MojoGrimoire.Elab.elabPrintOps_congr 10342077537985875370

MojoGrimoire.Elab.elabPrintArgs_congr 9246092750791145346

MojoGrimoire.Elab.elabAssign_congr 13532960277619020160

MojoGrimoire.Elab.indexEarlyOf_congr 4323235911568841452

MojoGrimoire.Elab.elabPlaceSum_congr 2403613690252671603

MojoGrimoire.Elab.elabWrapped_congr 1122145718544930294

MojoGrimoire.Elab.live_congr 2299087333132909221

MojoGrimoire.Elab.referents_congr 3230776427946526235
```
