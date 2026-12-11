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

:::readable MojoGrimoire.Elab.loop_out_congr MojoGrimoire.Elab.elabStmtTree_live MojoGrimoire.Elab.elabBlockTree_live
*Theorem: the same statements.* Making a statement or a block explicit
from its summaries gives the statements that `elabStmtLive` and
`elabBlockLive` give, and finds the same slots live before it, perhaps in
another order: the summaries find the slots that `liveStmt` finds, and the
explicit form depends only on which slots are live. The pass from the end
of a block finds what the block assigns on every path (`mustStep_eq`).
:::

:::readable MojoGrimoire.Elab.elabBody_live
*Theorem: the same bodies.* A body made explicit from its summaries is the
body that `elabBlockLive` makes explicit.
:::

```pins
MojoGrimoire.Elab.loop_out_congr 10028355146554815715

MojoGrimoire.Elab.elabStmtTree_live 15344076612431255335

MojoGrimoire.Elab.elabBlockTree_live 1607677514173388576

MojoGrimoire.Elab.elabBody_live 4845783481545162089
```
