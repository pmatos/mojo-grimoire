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

:::readable MojoGrimoire.Elab.contains_union_nil MojoGrimoire.Elab.simple_plain MojoGrimoire.Elab.stmtSum MojoGrimoire.Elab.expr_mem MojoGrimoire.Elab.stmtSum_mem MojoGrimoire.Elab.jumpsOut MojoGrimoire.Elab.retSum MojoGrimoire.Elab.retSum_mem MojoGrimoire.Elab.NodeSum MojoGrimoire.Elab.NodeSum.at MojoGrimoire.Elab.LiveTree MojoGrimoire.Elab.closing MojoGrimoire.Elab.LiveTree.apply MojoGrimoire.Elab.blockSum MojoGrimoire.Elab.armInputs MojoGrimoire.Elab.armsSum MojoGrimoire.Elab.armsSum_mem MojoGrimoire.Elab.treeStmt MojoGrimoire.Elab.treeBlock
*Definition.* An ordinary statement has a summary of its own. A `break`, a
`continue`, and a `raise` or a `return` that a handler or a cleanup takes
have a summary over the slots live where they go. An `if` has the trees of
its branches and records the ways out that read a destination around it.
When there is none, the two branches share a single continuation, and their
combined summary, in which a branch that cannot run reads as the other
(`runArms`), composes once with that of the following block. When only
the first branch counts, as for a body whose cleanup follows it, its summary
is used as it is (`armsSum`).

A `raise` whose error goes out of the function has the constant summary of
the slots it uses and the kept slots, and a `return` that no cleanup takes
likewise.

A loop has the tree of its body and a summary in which `break` and
`continue` have their destinations. The other ways out of its body still
read theirs. The body of a loop whose test is never true uses nothing. A block
composes its statements from the end back to the start, each in the
scope that precedes it.
:::

:::readable MojoGrimoire.Elab.WaySums MojoGrimoire.Elab.WaySums.at MojoGrimoire.Elab.WaySums.of MojoGrimoire.Elab.WaySums.of_at MojoGrimoire.Elab.wayInput MojoGrimoire.Elab.armSums
*Definition: where the ways out of a body go.* In the body of a `try`, an
error goes to the slots live where the handler starts, and one of its `else`
clause to where an error of the whole `try` goes. In the body of a `finally`, each way goes to the summary of
the cleanup, applied to where that way goes on to: a `return` out of the
function to the kept slots and the value that it returns, an error to its
own destination, a `break` or a `continue` to that of the loop. The failure of
a case goes to the summary of the cases after it. Each summary
is found once, when it is first needed, and so is the one for the start of the
second block, to which the normal end of a body with a cleanup or an `else`
clause goes. In a `with` whose `__exit__` takes errors, an error alone goes
where the statement sends it.
:::

:::readable MojoGrimoire.Elab.LiveTree.leaves MojoGrimoire.Elab.LiveTree.leaves_node MojoGrimoire.Elab.wayPast MojoGrimoire.Elab.armWays MojoGrimoire.Elab.armWays_contains MojoGrimoire.Elab.loopWays MojoGrimoire.Elab.loopWays_contains MojoGrimoire.Elab.Way.mem_all
*Definition: the destinations that a tree reads.* A tree records the ways
out that need a destination from around it. A loop supplies those of its
own `break` and `continue`, a handler that of the errors of its body, and a
cleanup every destination of its body, but then goes on to those around it. An
error of an `else` clause needs the one that an error of the whole `try` does
(`wayPast`). A `match` supplies that of the failure of its cases.
:::

```pins
MojoGrimoire.Elab.armInputs 8587574575316943667

MojoGrimoire.Elab.expr_mem 408200522312879783

MojoGrimoire.Elab.SameMembers 8579937022027270770

MojoGrimoire.Elab.SameMembers.refl 14899860681265705333

MojoGrimoire.Elab.SameMembers.union 9579874623575608542

MojoGrimoire.Elab.SameMembers.diff_right 7655451692573752330

MojoGrimoire.Elab.SameMembers.diff 12524196446800416810

MojoGrimoire.Elab.SameMembers.filter 2293944391184439809

MojoGrimoire.Elab.SameMembers.append 835482577660778324

MojoGrimoire.Elab.SameMembers.heldBy 8725614682728672856

MojoGrimoire.Elab.contains_union_nil 9118684941878999312

MojoGrimoire.Elab.simple_plain 17479741149981403784

MojoGrimoire.Elab.stmtSum 14943782571212415577

MojoGrimoire.Elab.LiveTree 4628938125306568035

MojoGrimoire.Elab.blockSum 9490310038105974499

MojoGrimoire.Elab.treeStmt 17561590355576536

MojoGrimoire.Elab.treeBlock 14313880493736784404

MojoGrimoire.Elab.stmtSum_mem 1935574092928534455

MojoGrimoire.Elab.LiveTree.apply 6993504134541319892

MojoGrimoire.Elab.jumpsOut 3190643940724890884

MojoGrimoire.Elab.retSum 10494488536245364801

MojoGrimoire.Elab.retSum_mem 12168945414920514398

MojoGrimoire.Elab.NodeSum 9687681071630477321

MojoGrimoire.Elab.NodeSum.at 6575292576976330850

MojoGrimoire.Elab.closing 11447717404150732209

MojoGrimoire.Elab.WaySums 16168287242776840381

MojoGrimoire.Elab.WaySums.at 3920284265422637068

MojoGrimoire.Elab.WaySums.of 5256965530752969106

MojoGrimoire.Elab.WaySums.of_at 14369126841761708893

MojoGrimoire.Elab.wayInput 2200518218414954318

MojoGrimoire.Elab.armSums 1378547794295625301

MojoGrimoire.Elab.LiveTree.leaves 6981661078196099580

MojoGrimoire.Elab.LiveTree.leaves_node 16745617663713822706

MojoGrimoire.Elab.armWays 2751859307579198105

MojoGrimoire.Elab.armWays_contains 9807188801076835163

MojoGrimoire.Elab.loopWays 13921879441498378377

MojoGrimoire.Elab.loopWays_contains 18012843087320488928

MojoGrimoire.Elab.Way.mem_all 6926396504773845771

MojoGrimoire.Elab.armsSum 13885587916563966746

MojoGrimoire.Elab.armsSum_mem 10366292196203229403

MojoGrimoire.Elab.wayPast 4067858215910584096
```
