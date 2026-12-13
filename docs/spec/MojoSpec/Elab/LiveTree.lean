import VersoManual
import MojoGrimoire.Elab.LiveTree
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.LiveTree`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The summaries of a body: readable blocks" =>

:::moduleDocs
:::

The summaries of a body are built once, bottom up, and kept in a tree that
follows its blocks, so that the slots live before each loop are read from
its summary instead of being found again by walking its body at each
enclosing loop. They find exactly the slots that `liveStmt` and
`liveBlock` find, including where a statement exits a loop.

:::readable MojoGrimoire.Elab.SameMembers MojoGrimoire.Elab.SameMembers.refl MojoGrimoire.Elab.SameMembers.union MojoGrimoire.Elab.SameMembers.diff_right MojoGrimoire.Elab.SameMembers.diff MojoGrimoire.Elab.SameMembers.filter MojoGrimoire.Elab.SameMembers.append MojoGrimoire.Elab.SameMembers.heldBy
*Definition: the same members.* Two lists of places have the same members
when each place is in both or in neither. Unions, differences, filters and
concatenations of such lists have the same members, and the parts that
such lists of dying slots hold are the same.
:::

:::readable MojoGrimoire.Elab.contains_union_nil MojoGrimoire.Elab.simple_plain MojoGrimoire.Elab.stmtSum MojoGrimoire.Elab.stmtSum_mem MojoGrimoire.Elab.LiveTree MojoGrimoire.Elab.LiveTree.hasExit MojoGrimoire.Elab.branchSum MojoGrimoire.Elab.LiveTree.apply MojoGrimoire.Elab.blockSum MojoGrimoire.Elab.LiveTree.sum MojoGrimoire.Elab.LiveTree.kids MojoGrimoire.Elab.treeStmt MojoGrimoire.Elab.treeBlock
*Definition.* An ordinary statement has a summary of its own. A jump
selects the destination of `break` or `continue`. An `if` has the trees of
its branches and records whether either branch can take such an exit.
When neither can, the two branches share a single continuation. Their
combined summary composes once with that of the following block.

A loop has the tree of its body and a summary with both exit destinations
bound. Only the slots live after the loop remain to be supplied. A block
composes its statements from the end back to the start, each in the
scope that precedes it.
:::

:::readable MojoGrimoire.Elab.treeStmt_hasExit MojoGrimoire.Elab.treeBlock_hasExit MojoGrimoire.Elab.stmtSum_exits MojoGrimoire.Elab.treeStmt_exits MojoGrimoire.Elab.treeBlock_exits MojoGrimoire.Elab.treeBlock_atLoop
*Theorem.* A tree records exactly the exits that need the enclosing
loop. It leaves their destinations open. The same tree therefore serves
before and after the slots live at either exit become known.
:::

:::readable MojoGrimoire.Elab.loop_live MojoGrimoire.Elab.ExitInputs MojoGrimoire.Elab.ExitInputs.weaken MojoGrimoire.Elab.treeStmt_inputs MojoGrimoire.Elab.treeBlock_inputs MojoGrimoire.Elab.exitSummaries MojoGrimoire.Elab.exitSummaries_ok
*Theorem.* Substituting summaries for the destinations gives the slots
live before the statement or block whenever each destination it uses
has the right live slots. In particular, both passes through a loop body
may share the same tree. For a statement considered on its own, the
surrounding scope supplies the two exit destinations.
:::

:::readable MojoGrimoire.Elab.treeStmt_mem MojoGrimoire.Elab.treeBlock_mem MojoGrimoire.Elab.treeLoop_mem MojoGrimoire.Elab.liveStmt_congr
*Theorem.* Every statement and block has the same live slots as given
by `liveStmt` and `liveBlock` respectively. The summary read at the head
of a loop has this property as well. Reordering the slots live after a
statement preserves membership before it.
:::

```pins
MojoGrimoire.Elab.SameMembers 589619739847340154

MojoGrimoire.Elab.SameMembers.refl 14899860681265705333

MojoGrimoire.Elab.SameMembers.union 9579874623575608542

MojoGrimoire.Elab.SameMembers.diff_right 7655451692573752330

MojoGrimoire.Elab.SameMembers.diff 12524196446800416810

MojoGrimoire.Elab.SameMembers.filter 2293944391184439809

MojoGrimoire.Elab.SameMembers.append 835482577660778324

MojoGrimoire.Elab.SameMembers.heldBy 8725614682728672856

MojoGrimoire.Elab.contains_union_nil 9118684941878999312

MojoGrimoire.Elab.simple_plain 17479741149981403784

MojoGrimoire.Elab.stmtSum 18162821017128197090

MojoGrimoire.Elab.LiveTree 5552375687116979547

MojoGrimoire.Elab.LiveTree.sum 17360367979597780435

MojoGrimoire.Elab.LiveTree.kids 10239596813535018336

MojoGrimoire.Elab.blockSum 11954741977170542145

MojoGrimoire.Elab.treeStmt 13552043937244584911

MojoGrimoire.Elab.treeBlock 610661586618543000

MojoGrimoire.Elab.loop_live 9671272934525858659

MojoGrimoire.Elab.treeStmt_mem 12262379883084222524

MojoGrimoire.Elab.treeBlock_mem 8396670499115854254

MojoGrimoire.Elab.liveStmt_congr 15682884178267801205

MojoGrimoire.Elab.stmtSum_mem 9589283742700415640

MojoGrimoire.Elab.LiveTree.hasExit 6709179775596248154

MojoGrimoire.Elab.branchSum 4928159424783773305

MojoGrimoire.Elab.LiveTree.apply 17848779326154178648

MojoGrimoire.Elab.treeStmt_hasExit 968848571176404540

MojoGrimoire.Elab.treeBlock_hasExit 5570419290235583919

MojoGrimoire.Elab.stmtSum_exits 12503225887809234641

MojoGrimoire.Elab.treeStmt_exits 17848944659815967137

MojoGrimoire.Elab.treeBlock_exits 14820774420167605867

MojoGrimoire.Elab.treeBlock_atLoop 6368088961483121199

MojoGrimoire.Elab.ExitInputs 9829570828322603981

MojoGrimoire.Elab.ExitInputs.weaken 2400067519476411856

MojoGrimoire.Elab.treeStmt_inputs 8441817397012853211

MojoGrimoire.Elab.treeBlock_inputs 2667917827377397265

MojoGrimoire.Elab.exitSummaries 5854620453104933937

MojoGrimoire.Elab.exitSummaries_ok 14640056974414692977

MojoGrimoire.Elab.treeLoop_mem 15321206340201132282
```
