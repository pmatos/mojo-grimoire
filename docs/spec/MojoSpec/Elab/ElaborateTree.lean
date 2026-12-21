import VersoManual
import MojoGrimoire.Elab.ElaborateTree
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.ElaborateTree`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Destruction from the summaries: readable blocks" =>

:::moduleDocs
:::

A body is made explicit from the summaries of its liveness: each loop
reads the slots live before it from its summary. This gives the same
statements as finding them with `liveStmt`, which walks the body of each
loop again at each loop around it.

:::readable MojoGrimoire.Elab.elabBlockTree_must
*Theorem: what a block assigns, in one pass.* Making a block explicit also
finds, from the end of the block, what it assigns on every path, for any
summaries and any slots live after it (`mustStep_eq`).
:::

:::readable MojoGrimoire.Elab.SameMembers.ite MojoGrimoire.Elab.SameMembers.runArms_fst MojoGrimoire.Elab.SameMembers.runArms_snd MojoGrimoire.Elab.SameExits MojoGrimoire.Elab.raiseDest_same MojoGrimoire.Elab.SameExits.atLoop MojoGrimoire.Elab.withExits_atLoop MojoGrimoire.Elab.SameExits.noArm MojoGrimoire.Elab.yesExits MojoGrimoire.Elab.SameExits.yesArm MojoGrimoire.Elab.withExits_noArm MojoGrimoire.Elab.withExits_yesArm MojoGrimoire.Elab.liveStmt_exits MojoGrimoire.Elab.simple_out_exits MojoGrimoire.Elab.simple_out_congr MojoGrimoire.Elab.heldBy_exits MojoGrimoire.Elab.withExits_env
*Theorem.* Two sets of destinations agree when they give the
same members at each exit, and where an error goes, so the slots where
an error lands agree too. The branches of an
`if` keep agreeing destinations. Reordering those lists and the slots live
after a statement preserves the slots live before it. The environment
and the parts held by dying slots are unchanged. A statement with no
nested block has the same explicit form.
:::

:::readable MojoGrimoire.Elab.loop_out_congr MojoGrimoire.Elab.elabStmtTree_exits MojoGrimoire.Elab.elabBlockTree_exits MojoGrimoire.Elab.elabStmtTree_live MojoGrimoire.Elab.elabBlockTree_live MojoGrimoire.Elab.elabBlockLive_yesArm
*Theorem.* Making any statement or block explicit from its summaries
gives exactly the statements that `elabStmtLive` and `elabBlockLive`
give, in the same order. The lists of slots live on entry may differ in
order but have the same members. At a loop, this is enough to give the
body matching destinations for both `break` and `continue`. The protected
body of a `try` destroys the same values, in the same order, for any
order of the slots where its errors go.
:::

:::readable MojoGrimoire.Elab.elabBody_live
*Theorem.* A function body made explicit from its summaries is exactly
the body that `elabBlockLive` gives.
:::

```pins
MojoGrimoire.Elab.SameMembers.runArms_snd 16030957161515088236

MojoGrimoire.Elab.SameMembers.runArms_fst 11412291411234665791

MojoGrimoire.Elab.raiseDest_same 14876986427478795703

MojoGrimoire.Elab.SameMembers.ite 4306677955720688144

MojoGrimoire.Elab.elabBlockLive_yesArm 13963631984989642462

MojoGrimoire.Elab.withExits_yesArm 2535041984788460825

MojoGrimoire.Elab.withExits_noArm 8305050066169290518

MojoGrimoire.Elab.SameExits.yesArm 322724526092822635

MojoGrimoire.Elab.yesExits 5402822506678134491

MojoGrimoire.Elab.SameExits.noArm 3571043564263242364

MojoGrimoire.Elab.elabBlockTree_must 1443358883116668820

MojoGrimoire.Elab.loop_out_congr 10028355146554815715

MojoGrimoire.Elab.elabStmtTree_live 15344076612431255335

MojoGrimoire.Elab.elabBlockTree_live 5691367144293707442

MojoGrimoire.Elab.elabBody_live 9020167645141690627

MojoGrimoire.Elab.SameExits 6212727784120053323

MojoGrimoire.Elab.SameExits.atLoop 9530094865359165873

MojoGrimoire.Elab.withExits_atLoop 6654536450357417542

MojoGrimoire.Elab.liveStmt_exits 14896878656247253536

MojoGrimoire.Elab.simple_out_exits 8906053401975641252

MojoGrimoire.Elab.simple_out_congr 7965523728712667676

MojoGrimoire.Elab.heldBy_exits 9000188042377196008

MojoGrimoire.Elab.withExits_env 15942753250859515480

MojoGrimoire.Elab.elabStmtTree_exits 4647688191779877562

MojoGrimoire.Elab.elabBlockTree_exits 16067624761096907027
```
