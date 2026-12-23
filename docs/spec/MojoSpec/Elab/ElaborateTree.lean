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

:::readable MojoGrimoire.Elab.elabStmtTree_exits MojoGrimoire.Elab.elabBlockTree_exits MojoGrimoire.Elab.elabStmtTree_live MojoGrimoire.Elab.elabBlockTree_live
*Theorem.* Making any statement or block explicit from its summaries
gives exactly the statements that `elabStmtLive` and `elabBlockLive`
give, in the same order. The lists of slots live on entry may differ in
order but have the same members. This is enough to give the body
of a loop, and that of a `try` or a `finally`, matching destinations for each
way out.
:::

:::readable MojoGrimoire.Elab.elabBody_live
*Theorem.* A function body made explicit from its summaries is exactly
the body that `elabBlockLive` gives.
:::

```pins
MojoGrimoire.Elab.elabBlockTree_must 1443358883116668820

MojoGrimoire.Elab.elabStmtTree_live 15344076612431255335

MojoGrimoire.Elab.elabBlockTree_live 5691367144293707442

MojoGrimoire.Elab.elabBody_live 17948085973611770192

MojoGrimoire.Elab.elabStmtTree_exits 4647688191779877562

MojoGrimoire.Elab.elabBlockTree_exits 16067624761096907027
```
