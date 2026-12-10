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
`liveBlock` find.

:::readable MojoGrimoire.Elab.SameMembers MojoGrimoire.Elab.SameMembers.refl MojoGrimoire.Elab.SameMembers.trans MojoGrimoire.Elab.SameMembers.union MojoGrimoire.Elab.SameMembers.diff_right MojoGrimoire.Elab.SameMembers.diff MojoGrimoire.Elab.SameMembers.any_eq MojoGrimoire.Elab.SameMembers.filter MojoGrimoire.Elab.SameMembers.append MojoGrimoire.Elab.SameMembers.heldBy_eq MojoGrimoire.Elab.SameMembers.heldBy
*Definition: the same members.* Two lists of places have the same members
when each place is in both or in neither. Unions, differences, filters and
concatenations of such lists have the same members, and the parts that
such lists of dying slots hold are the same.
:::

:::readable MojoGrimoire.Elab.contains_union_nil MojoGrimoire.Elab.simple_plain MojoGrimoire.Elab.stmtSum MojoGrimoire.Elab.LiveTree MojoGrimoire.Elab.LiveTree.sum MojoGrimoire.Elab.LiveTree.kids MojoGrimoire.Elab.blockSum MojoGrimoire.Elab.treeStmt MojoGrimoire.Elab.treeBlock
*Definition: the tree of summaries.* A statement without a block has the
summary of a simple statement; an `if` has the summary built from those of
its branches, and keeps their trees; a loop has the summary built from
that of its body, and keeps its tree. The summary of a block is that of
its first statement after that of the rest, each in the slots in scope
before it.
:::

:::readable MojoGrimoire.Elab.loop_live MojoGrimoire.Elab.treeStmt_mem MojoGrimoire.Elab.treeBlock_mem MojoGrimoire.Elab.liveStmt_congr MojoGrimoire.Elab.liveBlock_congr
*Theorem: summaries find the live slots.* The summary of a statement finds
live before it exactly the slots that `liveStmt` finds, and the summary of
a block those that `liveBlock` finds. So the slots live before a statement
depend only on which slots are live after it, not on their order.
:::

```pins
MojoGrimoire.Elab.SameMembers 589619739847340154

MojoGrimoire.Elab.SameMembers.refl 14899860681265705333

MojoGrimoire.Elab.SameMembers.trans 11989043046903219889

MojoGrimoire.Elab.SameMembers.union 9579874623575608542

MojoGrimoire.Elab.SameMembers.diff_right 7655451692573752330

MojoGrimoire.Elab.SameMembers.diff 12524196446800416810

MojoGrimoire.Elab.SameMembers.any_eq 1002680317422704411

MojoGrimoire.Elab.SameMembers.filter 2293944391184439809

MojoGrimoire.Elab.SameMembers.append 835482577660778324

MojoGrimoire.Elab.SameMembers.heldBy_eq 14026147437642452145

MojoGrimoire.Elab.SameMembers.heldBy 8725614682728672856

MojoGrimoire.Elab.contains_union_nil 9118684941878999312

MojoGrimoire.Elab.simple_plain 17479741149981403784

MojoGrimoire.Elab.stmtSum 13560648702614305999

MojoGrimoire.Elab.LiveTree 11922705999987872851

MojoGrimoire.Elab.LiveTree.sum 5464869284150306717

MojoGrimoire.Elab.LiveTree.kids 4621520763614819147

MojoGrimoire.Elab.blockSum 14837342176506373372

MojoGrimoire.Elab.treeStmt 9264490563899685246

MojoGrimoire.Elab.treeBlock 610661586618543000

MojoGrimoire.Elab.loop_live 10155838997213884965

MojoGrimoire.Elab.treeStmt_mem 12671507896136218466

MojoGrimoire.Elab.treeBlock_mem 8801611672037058273

MojoGrimoire.Elab.liveStmt_congr 15682884178267801205

MojoGrimoire.Elab.liveBlock_congr 9585780417923408019
```
