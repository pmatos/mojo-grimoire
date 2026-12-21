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

:::readable MojoGrimoire.Elab.contains_union_nil MojoGrimoire.Elab.simple_plain MojoGrimoire.Elab.stmtSum MojoGrimoire.Elab.raiseJumps MojoGrimoire.Elab.expr_mem MojoGrimoire.Elab.stmtSum_mem MojoGrimoire.Elab.LiveTree MojoGrimoire.Elab.LiveTree.hasExit MojoGrimoire.Elab.LiveTree.hasRaise MojoGrimoire.Elab.branchSum MojoGrimoire.Elab.LiveTree.apply MojoGrimoire.Elab.blockSum MojoGrimoire.Elab.LiveTree.sum MojoGrimoire.Elab.errInputs MojoGrimoire.Elab.destSum MojoGrimoire.Elab.armInputs MojoGrimoire.Elab.treeStmt MojoGrimoire.Elab.treeBlock
*Definition.* An ordinary statement has a summary of its own. A jump
selects the destination of `break` or `continue`. An `if` has the trees of
its branches and records whether either branch can take such an exit.
When neither can, the two branches share a single continuation. Their
combined summary, in which a branch that cannot run reads as the other
(`runArms`), composes once with that of the following block.

A `raise` whose error goes out of the function has the constant summary of
the slots it uses and the kept slots. One in the protected body of a `try`
or a `finally` jumps: its summary reads the slots where its error goes from
a third destination. The `if` of a `try` supplies those live at the start
of the handler and those live after the statement. The `if` of a `finally`
supplies those live at the start of the cleanup when the error goes on
after it: the kept slots, the destination around it, or the slots live
after the statement. An `if` records whether its first branch holds such
a jump only when that branch is no protected body, since the body's jumps
end at its own `if`, or is the body of a `finally` whose error jumps on.

A loop has the tree of its body and a summary with both exit destinations
bound. Only the slots live after the loop remain to be supplied. A block
composes its statements from the end back to the start, each in the
scope that precedes it.
:::

:::readable MojoGrimoire.Elab.treeStmt_hasExit MojoGrimoire.Elab.treeBlock_hasExit
*Theorem.* A tree records exactly the exits that need the enclosing
loop.
:::

```pins
MojoGrimoire.Elab.destSum 2801554652468127092

MojoGrimoire.Elab.errInputs 5831153590552660352

MojoGrimoire.Elab.armInputs 3632765584164624157

MojoGrimoire.Elab.LiveTree.hasRaise 15263529321924246064

MojoGrimoire.Elab.expr_mem 616384810271298254

MojoGrimoire.Elab.raiseJumps 2512392489885355444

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

MojoGrimoire.Elab.stmtSum 9860099781603707923

MojoGrimoire.Elab.LiveTree 14590024300965806004

MojoGrimoire.Elab.LiveTree.sum 8975971554245368186


MojoGrimoire.Elab.blockSum 11954741977170542145

MojoGrimoire.Elab.treeStmt 7215218826624264723

MojoGrimoire.Elab.treeBlock 610661586618543000





MojoGrimoire.Elab.stmtSum_mem 3974801190903418235

MojoGrimoire.Elab.LiveTree.hasExit 7406587485024019026

MojoGrimoire.Elab.branchSum 4928159424783773305

MojoGrimoire.Elab.LiveTree.apply 16358818221379436391

MojoGrimoire.Elab.treeStmt_hasExit 968848571176404540

MojoGrimoire.Elab.treeBlock_hasExit 5570419290235583919











```
