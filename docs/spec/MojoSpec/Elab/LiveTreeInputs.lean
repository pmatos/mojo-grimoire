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

:::readable MojoGrimoire.Elab.stmtSum_exits MojoGrimoire.Elab.yesArm_exits MojoGrimoire.Elab.noArm_exits MojoGrimoire.Elab.inLoop_exits MojoGrimoire.Elab.treeStmt_exits MojoGrimoire.Elab.treeBlock_exits MojoGrimoire.Elab.treeBlock_atLoop MojoGrimoire.Elab.treeBlock_yesArm MojoGrimoire.Elab.inLoop_raising MojoGrimoire.Elab.atLoop_raising
*Theorem.* A tree leaves the destinations of its exits open, the slots
where the errors of a protected body go among them. The same tree
therefore serves before and after the slots live at each destination
become known. In a loop's body, an error never jumps.
:::

:::readable MojoGrimoire.Elab.loop_live MojoGrimoire.Elab.ExitInputs MojoGrimoire.Elab.ExitInputs.weaken MojoGrimoire.Elab.ExitInputs.noArm MojoGrimoire.Elab.ExitInputs.yesArm MojoGrimoire.Elab.treeStmt_inputs MojoGrimoire.Elab.treeBlock_inputs MojoGrimoire.Elab.exitSummaries MojoGrimoire.Elab.exitSummaries_ok
*Theorem.* Substituting summaries for the destinations gives the slots
live before the statement or block whenever each destination it uses
has the right live slots. In particular, both passes through a loop body
may share the same tree. In the protected body of a `try`, the
destination of an error is the summary of the handler together with what
follows the statement; in that of a `finally`, it is the summary of the
cleanup applied where the error goes on after it. For a statement considered on
its own, the surrounding scope supplies the three destinations.
:::

:::readable MojoGrimoire.Elab.LiveTree.kids MojoGrimoire.Elab.treeStmt_mem MojoGrimoire.Elab.treeBlock_mem MojoGrimoire.Elab.treeLoop_mem MojoGrimoire.Elab.liveStmt_congr
*Theorem.* The trees of the blocks of an `if` or a loop are read back from
its tree. Every statement and block has the same live slots as given
by `liveStmt` and `liveBlock` respectively. The summary read at the head
of a loop has this property as well. Reordering the slots live after a
statement preserves membership before it.
:::

```pins
MojoGrimoire.Elab.LiveTree.kids 16218570373540574148

MojoGrimoire.Elab.liveStmt_congr 15682884178267801205

MojoGrimoire.Elab.treeLoop_mem 15321206340201132282

MojoGrimoire.Elab.treeBlock_mem 8396670499115854254

MojoGrimoire.Elab.treeStmt_mem 12262379883084222524

MojoGrimoire.Elab.exitSummaries_ok 2111854044632680197

MojoGrimoire.Elab.exitSummaries 18322586623959080376

MojoGrimoire.Elab.treeBlock_inputs 341103177818868931

MojoGrimoire.Elab.treeStmt_inputs 7479562831715126258

MojoGrimoire.Elab.ExitInputs.yesArm 4954524213522301529

MojoGrimoire.Elab.ExitInputs.noArm 955788017543866177

MojoGrimoire.Elab.ExitInputs.weaken 9157038303848392290

MojoGrimoire.Elab.ExitInputs 13786059160404007206

MojoGrimoire.Elab.loop_live 6035461750676167368

MojoGrimoire.Elab.atLoop_raising 18152120597765971509

MojoGrimoire.Elab.inLoop_raising 2654203199069343713

MojoGrimoire.Elab.treeBlock_yesArm 10578941502073183733

MojoGrimoire.Elab.treeBlock_atLoop 6368088961483121199

MojoGrimoire.Elab.treeBlock_exits 4648299154815707881

MojoGrimoire.Elab.treeStmt_exits 958053573967210502

MojoGrimoire.Elab.inLoop_exits 16570514351229425139

MojoGrimoire.Elab.noArm_exits 2840034088364511982

MojoGrimoire.Elab.yesArm_exits 6354059885449032686

MojoGrimoire.Elab.stmtSum_exits 664308403176482312

```
