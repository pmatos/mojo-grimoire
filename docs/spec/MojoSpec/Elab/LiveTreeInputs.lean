import VersoManual
import MojoGrimoire.Elab.LiveTreeInputs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.LiveTreeInputs`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The summaries with their destinations: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.stmtSum_exits MojoGrimoire.Elab.retSum_exits MojoGrimoire.Elab.yesArm_exits MojoGrimoire.Elab.noArm_exits MojoGrimoire.Elab.treeStmt_exits MojoGrimoire.Elab.treeBlock_exits MojoGrimoire.Elab.treeBlock_atLoop MojoGrimoire.Elab.treeBlock_yesArm
*Theorem.* A tree leaves the destinations of its exits open, the slots
where the errors of a protected body go among them. The same tree
therefore serves before and after the slots live at each destination
become known.
:::

:::readable MojoGrimoire.Elab.loop_live MojoGrimoire.Elab.wayOn_jumps MojoGrimoire.Elab.wayInput_mem MojoGrimoire.Elab.closing_mem MojoGrimoire.Elab.ExitInputs MojoGrimoire.Elab.ExitInputs.weaken MojoGrimoire.Elab.ExitInputs.noArm MojoGrimoire.Elab.ExitInputs.yesArm MojoGrimoire.Elab.treeStmt_inputs MojoGrimoire.Elab.treeBlock_inputs MojoGrimoire.Elab.exitSummaries MojoGrimoire.Elab.exitSummaries_ok
*Theorem.* Substituting summaries for the destinations gives the slots
live before the statement or block whenever each destination it uses
has the right live slots. In particular, both passes through a loop body
may share the same tree. In the protected body of a `try`, the
destination of an error is the summary of the handler together with what
follows the statement; in that of a `finally`, the destination of each way is
the summary of the cleanup applied where that way goes on after it; and in an
`else` clause, that of an error is the one that an error of the whole `try`
has. For a
statement considered on its own, the surrounding scope supplies the
destinations.
:::

:::readable MojoGrimoire.Elab.LiveTree.kids MojoGrimoire.Elab.treeStmt_mem MojoGrimoire.Elab.treeBlock_mem MojoGrimoire.Elab.liveStmt_congr
*Theorem.* The trees of the blocks of an `if` or a loop are read back from
its tree. Every statement and block has the same live slots as given
by `liveStmt` and `liveBlock` respectively. The summary read at the head
of a loop has this property as well. Reordering the slots live after a
statement preserves membership before it.
:::

```pins
MojoGrimoire.Elab.LiveTree.kids 15231051145385793528

MojoGrimoire.Elab.liveStmt_congr 15682884178267801205

MojoGrimoire.Elab.treeBlock_mem 8396670499115854254

MojoGrimoire.Elab.treeStmt_mem 12262379883084222524

MojoGrimoire.Elab.exitSummaries_ok 9841051938460110273

MojoGrimoire.Elab.exitSummaries 5698639037613148007

MojoGrimoire.Elab.treeBlock_inputs 13342297832253597239

MojoGrimoire.Elab.treeStmt_inputs 8873915594299357723

MojoGrimoire.Elab.ExitInputs.yesArm 4189686419242687279

MojoGrimoire.Elab.ExitInputs.noArm 17620631728792635581

MojoGrimoire.Elab.ExitInputs.weaken 12915522365487441311

MojoGrimoire.Elab.ExitInputs 18053054609795098009

MojoGrimoire.Elab.loop_live 11977064568596954708

MojoGrimoire.Elab.treeBlock_yesArm 8270269849930271257

MojoGrimoire.Elab.treeBlock_atLoop 4436171617983426211

MojoGrimoire.Elab.treeBlock_exits 15844562637484327408

MojoGrimoire.Elab.treeStmt_exits 8495693762662461429

MojoGrimoire.Elab.noArm_exits 3973211266096149108

MojoGrimoire.Elab.yesArm_exits 15816161411515506087

MojoGrimoire.Elab.stmtSum_exits 11554951512178602607

MojoGrimoire.Elab.retSum_exits 10835484665026286263

MojoGrimoire.Elab.wayInput_mem 12290238605618770382

MojoGrimoire.Elab.closing_mem 10761989191429861777

MojoGrimoire.Elab.wayOn_jumps 13559635704977562728
```
