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

:::readable MojoGrimoire.Elab.SameExits MojoGrimoire.Elab.SameExits.atLoop MojoGrimoire.Elab.withExits_atLoop MojoGrimoire.Elab.liveStmt_exits MojoGrimoire.Elab.simple_out_exits MojoGrimoire.Elab.simple_out_congr MojoGrimoire.Elab.heldBy_exits MojoGrimoire.Elab.withExits_env
*Theorem.* Two pairs of loop destinations agree when they give the
same members at each exit. Reordering those lists and the slots live
after a statement preserves the slots live before it. The environment
and the parts held by dying slots are unchanged. A statement with no
nested block has the same explicit form.
:::

:::readable MojoGrimoire.Elab.loop_out_congr MojoGrimoire.Elab.elabStmtTree_exits MojoGrimoire.Elab.elabBlockTree_exits MojoGrimoire.Elab.elabStmtTree_live MojoGrimoire.Elab.elabBlockTree_live
*Theorem.* Making any statement or block explicit from its summaries
gives exactly the statements that `elabStmtLive` and `elabBlockLive`
give, in the same order. The lists of slots live on entry may differ in
order but have the same members. At a loop, this is enough to give the
body matching destinations for both `break` and `continue`.
:::

:::readable MojoGrimoire.Elab.elabBody_live
*Theorem.* A function body made explicit from its summaries is exactly
the body that `elabBlockLive` gives.
:::

```pins
MojoGrimoire.Elab.elabBlockTree_must 1443358883116668820

MojoGrimoire.Elab.loop_out_congr 10028355146554815715

MojoGrimoire.Elab.elabStmtTree_live 15344076612431255335

MojoGrimoire.Elab.elabBlockTree_live 5691367144293707442

MojoGrimoire.Elab.elabBody_live 9020167645141690627

MojoGrimoire.Elab.SameExits 11255589306913687671

MojoGrimoire.Elab.SameExits.atLoop 15611359378042095689

MojoGrimoire.Elab.withExits_atLoop 1081743921073082251

MojoGrimoire.Elab.liveStmt_exits 14703150471651320860

MojoGrimoire.Elab.simple_out_exits 5912207702399535192

MojoGrimoire.Elab.simple_out_congr 7965523728712667676

MojoGrimoire.Elab.heldBy_exits 15602595926940142972

MojoGrimoire.Elab.withExits_env 4343067173210607647

MojoGrimoire.Elab.elabStmtTree_exits 15954534340306614252

MojoGrimoire.Elab.elabBlockTree_exits 7576965637321213986
```
