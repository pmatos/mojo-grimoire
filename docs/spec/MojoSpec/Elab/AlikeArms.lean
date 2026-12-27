import VersoManual
import MojoGrimoire.Elab.AlikeArms
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.AlikeArms`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Agreement of branches: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.SameMembers.ite MojoGrimoire.Elab.SameMembers.runArms_fst MojoGrimoire.Elab.SameMembers.runArms_snd MojoGrimoire.Elab.loop_out_congr MojoGrimoire.Elab.testDrops_congr
*Lemma.* Lists chosen alike from lists with the same members have the same
members, and so have the slots that an `if` reads from its branches. The order in which slots die
after a test depends only on the members of the list of what lives on. A loop
and the drops after it depend only on the members of the lists of what dies.
:::

:::readable MojoGrimoire.Elab.AlikeExits MojoGrimoire.Elab.SameExits MojoGrimoire.Elab.SameExits.atLoop MojoGrimoire.Elab.SameExits.noArm MojoGrimoire.Elab.SameExits.yesArm MojoGrimoire.Elab.withExits_atLoop MojoGrimoire.Elab.withExits_noArm MojoGrimoire.Elab.withExits_yesArm MojoGrimoire.Elab.withExits_env MojoGrimoire.Elab.heldBy_armParts MojoGrimoire.Elab.edgesLive_armParts MojoGrimoire.Elab.edgesLive_exits MojoGrimoire.Elab.edgesLive_same
*Definition and lemma: agreeing destinations.* Two sets of destinations
agree when each way out goes to the same slots, in any order. The branches of
an `if` and the body of a loop keep agreeing destinations.
:::

:::readable MojoGrimoire.Elab.liveStmt_exits MojoGrimoire.Elab.blockSum_exits MojoGrimoire.Elab.raiseDest_same MojoGrimoire.Elab.wayDest_same MojoGrimoire.Elab.atReturn_same MojoGrimoire.Elab.armExits_same
*Theorem.* For agreeing destinations, the slots live before a statement have
the same members, those found from the summaries of a block included. An
error, a `return`, and a way that goes on after a cleanup reach the same
slots.
:::

:::readable MojoGrimoire.Elab.elabReturn_same MojoGrimoire.Elab.elabAssign_same MojoGrimoire.Elab.simple_out_exits MojoGrimoire.Elab.simple_out_congr
*Theorem.* A `return`, an assignment, and any other statement with no block in it, has the same
explicit form for agreeing destinations and for any order of the slots live
after it.
:::

:::readable MojoGrimoire.Elab.AlikeBlocks MojoGrimoire.Elab.elabIfWith_same
*Theorem: branches.* An `if`, a `try` and a `finally` have the same explicit
form whenever their blocks have, and so have the copies of a cleanup.
:::

```pins
MojoGrimoire.Elab.SameMembers.ite 4306677955720688144

MojoGrimoire.Elab.SameMembers.runArms_fst 11412291411234665791

MojoGrimoire.Elab.SameMembers.runArms_snd 16030957161515088236

MojoGrimoire.Elab.loop_out_congr 2544205457381770106

MojoGrimoire.Elab.AlikeExits 10909910581168811625

MojoGrimoire.Elab.SameExits 11576598461118345487

MojoGrimoire.Elab.SameExits.atLoop 5639925786697613770

MojoGrimoire.Elab.SameExits.noArm 3571043564263242364

MojoGrimoire.Elab.SameExits.yesArm 788382530959849862

MojoGrimoire.Elab.withExits_atLoop 14424908973682773951

MojoGrimoire.Elab.withExits_noArm 1954913520059399426

MojoGrimoire.Elab.withExits_yesArm 16727312138235528079

MojoGrimoire.Elab.withExits_env 15942753250859515480

MojoGrimoire.Elab.liveStmt_exits 11242513284395104459

MojoGrimoire.Elab.blockSum_exits 1463164519615237406

MojoGrimoire.Elab.raiseDest_same 13458260631786646733

MojoGrimoire.Elab.wayDest_same 12171182407539971139

MojoGrimoire.Elab.atReturn_same 7490299117195744899

MojoGrimoire.Elab.armExits_same 16789626337630319344

MojoGrimoire.Elab.elabReturn_same 11217925530174668204

MojoGrimoire.Elab.elabAssign_same 1154852614815898966

MojoGrimoire.Elab.simple_out_exits 7114153958160179012

MojoGrimoire.Elab.simple_out_congr 7965523728712667676

MojoGrimoire.Elab.AlikeBlocks 13442534816368779815

MojoGrimoire.Elab.elabIfWith_same 12076804885543896734

MojoGrimoire.Elab.heldBy_armParts 11875909655001389399

MojoGrimoire.Elab.edgesLive_armParts 3972558884025200699

MojoGrimoire.Elab.edgesLive_exits 1885765946756494795

MojoGrimoire.Elab.edgesLive_same 1652124701950659973

MojoGrimoire.Elab.testDrops_congr 2942711629147194884
```
