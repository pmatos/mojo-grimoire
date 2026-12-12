import VersoManual
import MojoGrimoire.Check.InitializerControl
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Control flow during initialization" =>

:::moduleDocs
:::

An initializer must make each field ready before reading it, on every path that reaches the read. An assignment in a loop alone gives no such guarantee if the loop can run zero times.

:::readable MojoGrimoire.Check.checkCond_eq MojoGrimoire.Check.checkScope_block
The condition of an `if` or `while` must have type `Bool`. Leaving a scope preserves reachability. If the block adds no bindings, it also preserves the entire state reached at the end of the block.
:::

:::readable MojoGrimoire.Check.checkStmt_if MojoGrimoire.Check.joinStates_live
The two arms start with the same bindings, after evaluating the condition. Both arms may contribute events. Only a reachable arm can contribute a loop edge. When both can reach their ends, a part that may be uninitialized on either path remains pending after the join.
:::

:::readable MojoGrimoire.Check.checkStmt_bareReturn MojoGrimoire.Check.joinStates_deadLeft MojoGrimoire.Check.joinStates_deadRight
A bare `return` requires a valid exit from the current state. Only the other arm can then contribute to the join. If both arms return, the join is unreachable.
:::

:::readable MojoGrimoire.Check.join_last MojoGrimoire.Check.branch_last MojoGrimoire.Check.loop_last
Consider a receiver whose binding follows the ordinary parameters. When those parameter records agree, only the receiver record can differ after the join. A branch combines the pending paths of the arms that reach the join. A loop keeps the incoming pending paths.
:::

:::readable MojoGrimoire.Check.vars_beq MojoGrimoire.Check.loop_stable MojoGrimoire.Check.checkStmt_while
For a loop with no `break` or `continue` of its own, validation first covers the condition and body from the incoming state. Only a body that can reach its end can cause validation to revisit a changed loop head. When the head is unchanged, every variable record agrees, including the receiver after combining it with the loop’s outgoing record. At a changed head validation covers the condition and body again. The result may update ownership information even though the body might never run.
:::

:::readable MojoGrimoire.Check.initPart_covered
Filling a field can remove a pending path or replace it with more specific paths. It cannot introduce pending parts outside the ones that were already pending.
:::

:::readable MojoGrimoire.Check.QuietBlock MojoGrimoire.Check.QuietBlock.nil MojoGrimoire.Check.QuietBlock.assign MojoGrimoire.Check.QuietBlock.branch MojoGrimoire.Check.QuietBlock.loop MojoGrimoire.Check.QuietBlock.ret
An empty block, an assignment and a return have no loop exits. A conditional inherits this property when both arms have it. A nested loop contributes no exit to the surrounding block.
:::

:::readable MojoGrimoire.Check.StaysDead MojoGrimoire.Check.StaysDead.nil MojoGrimoire.Check.StaysDead.scoped MojoGrimoire.Check.StaysDead.ret
Consider blocks where an unreachable entry implies an unreachable end. An empty block has this property, and leaving a nested scope preserves it. A return marks the following statements unreachable even if it is itself unreachable.
:::

:::readable MojoGrimoire.Check.checkAssign_live MojoGrimoire.Check.StaysDead.assign
Assigning a plain value to a variable or a path of fields may change variable records. It leaves reachability unchanged, so a write cannot make the rest of an unreachable block reachable.
:::

:::readable MojoGrimoire.Check.StaysDead.branch MojoGrimoire.Check.StaysDead.loop
Validation of a plain condition preserves reachability. When neither arm can reach its end, the join remains unreachable. For a loop without its own loop exits, an unreachable entry leaves the exit unreachable on either visit to the condition.
:::

```pins
MojoGrimoire.Check.checkCond_eq 11488754505717914633

MojoGrimoire.Check.checkScope_block 16216952477423221492

MojoGrimoire.Check.checkStmt_if 4843120460974286184

MojoGrimoire.Check.joinStates_live 17454449579247185730

MojoGrimoire.Check.join_last 8822037092550381017

MojoGrimoire.Check.branch_last 12185414739991551342

MojoGrimoire.Check.loop_last 61579374188003118

MojoGrimoire.Check.checkStmt_while 10463357371800915456

MojoGrimoire.Check.initPart_covered 200678378490168322

MojoGrimoire.Check.QuietBlock 9199984298899236674

MojoGrimoire.Check.QuietBlock.nil 1031523341810190369

MojoGrimoire.Check.QuietBlock.assign 15296932125953818407

MojoGrimoire.Check.QuietBlock.branch 128491827893336009

MojoGrimoire.Check.QuietBlock.loop 10116348735329382553

MojoGrimoire.Check.checkStmt_bareReturn 1973261726379273481

MojoGrimoire.Check.joinStates_deadLeft 9391483068705118624

MojoGrimoire.Check.joinStates_deadRight 6584809986304888684

MojoGrimoire.Check.QuietBlock.ret 2817122118982731384

MojoGrimoire.Check.vars_beq 7398153051543993375

MojoGrimoire.Check.loop_stable 5472851722528284215

MojoGrimoire.Check.StaysDead 8035575083615746869

MojoGrimoire.Check.StaysDead.nil 11760972929410552183

MojoGrimoire.Check.StaysDead.scoped 15787828540228316242

MojoGrimoire.Check.StaysDead.ret 2209332584878366670

MojoGrimoire.Check.checkAssign_live 6374236624785995601

MojoGrimoire.Check.StaysDead.assign 598073558469340406

MojoGrimoire.Check.StaysDead.branch 1720210987101986330

MojoGrimoire.Check.StaysDead.loop 17651638120635951513
```
