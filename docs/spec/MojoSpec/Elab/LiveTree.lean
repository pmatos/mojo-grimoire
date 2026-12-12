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
enclosing loop. For statements without a `break` or a `continue`, they
find exactly the slots that `liveStmt` and `liveBlock` find.

:::readable MojoGrimoire.Elab.SameMembers MojoGrimoire.Elab.SameMembers.refl MojoGrimoire.Elab.SameMembers.union MojoGrimoire.Elab.SameMembers.diff_right MojoGrimoire.Elab.SameMembers.diff MojoGrimoire.Elab.SameMembers.filter MojoGrimoire.Elab.SameMembers.append MojoGrimoire.Elab.SameMembers.heldBy
*Definition: the same members.* Two lists of places have the same members
when each place is in both or in neither. Unions, differences, filters and
concatenations of such lists have the same members, and the parts that
such lists of dying slots hold are the same.
:::

:::readable MojoGrimoire.Elab.contains_union_nil MojoGrimoire.Elab.simple_plain MojoGrimoire.Elab.stmtSum MojoGrimoire.Elab.LiveTree MojoGrimoire.Elab.LiveTree.sum MojoGrimoire.Elab.LiveTree.kids MojoGrimoire.Elab.blockSum MojoGrimoire.Elab.treeStmt MojoGrimoire.Elab.treeBlock
*Definition: the tree of summaries.* A statement without a block has its
own summary; an `if` has the summary built from those of its branches,
and keeps their trees; a loop has the summary built from that of its body,
and keeps its tree. Each summary is computed when it is first read. The
summary of a block is that of its first statement after that of the rest,
each in the slots in scope before it.
:::

:::readable MojoGrimoire.Elab.loop_live MojoGrimoire.Elab.treeStmt_mem MojoGrimoire.Elab.treeBlock_mem MojoGrimoire.Elab.liveStmt_congr
*Theorem: summaries find the live slots.* The summary of a statement
without a `break` or a `continue` finds live before it exactly the slots
that `liveStmt` finds, and the summary of such a block those that
`liveBlock` finds. So the slots live before such a statement depend only
on which slots are live after it, not on their order. A `break` or a
`continue` goes on with the slots live where it goes, which depend on
those live after its loop, so a loop that holds one has no summary of its
own.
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

MojoGrimoire.Elab.stmtSum 12448070232701204553

MojoGrimoire.Elab.LiveTree 13047751000029035776

MojoGrimoire.Elab.LiveTree.sum 7600142522276631614

MojoGrimoire.Elab.LiveTree.kids 12127828952629896582

MojoGrimoire.Elab.blockSum 14837342176506373372

MojoGrimoire.Elab.treeStmt 18174651204655590278

MojoGrimoire.Elab.treeBlock 610661586618543000

MojoGrimoire.Elab.loop_live 14574034044865328901

MojoGrimoire.Elab.treeStmt_mem 4495868511295127723

MojoGrimoire.Elab.treeBlock_mem 9235521904860314910

MojoGrimoire.Elab.liveStmt_congr 9451196547920172114
```
