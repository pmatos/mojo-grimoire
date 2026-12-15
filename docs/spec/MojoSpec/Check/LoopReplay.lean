import VersoManual
import MojoGrimoire.Check.LoopReplay
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Repeated visits to a loop body" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.LoopReplay.Replay MojoGrimoire.Check.LoopReplay.remember MojoGrimoire.Check.LoopReplay.save MojoGrimoire.Check.LoopReplay.save_eq
A second visit to the same body from the same state gives the same
result. A successful visit can therefore stand for a later one if
the whole starting state agrees. This includes the variables, the
pending loop exits and the events already recorded. From a different
state the body must be considered afresh.
:::

:::readable MojoGrimoire.Check.LoopReplay.loop MojoGrimoire.Check.LoopReplay.loop_eq
Suppose the innermost of several loops assigns a field. Each loop
can then require another visit from the state at its next test.
The inner body may already have been visited from that very state
after its condition. Reusing the result leaves the rule for the
loop unchanged. In particular, both visits contribute their
reachable `break` exits, and only the first supplies the events of the body.
The body starts on the true edge. Only a possible false edge or a reachable
`break` lets the loop finish.
:::

:::readable MojoGrimoire.Check.LoopReplay.resetChanges MojoGrimoire.Check.LoopReplay.inScope MojoGrimoire.Check.LoopReplay.branches MojoGrimoire.Check.LoopReplay.stmt MojoGrimoire.Check.LoopReplay.scope MojoGrimoire.Check.LoopReplay.block MojoGrimoire.Check.LoopReplay.stmt_eq MojoGrimoire.Check.LoopReplay.scope_eq MojoGrimoire.Check.LoopReplay.block_eq
A repeated visit respects the scopes of the original block. The
operand history starts afresh for each statement. A branch still
starts from the state after its condition, restricted to the edge
that leads to it. Its local variables
still end at the branch boundary. These facts hold for every
statement, scope and block, including those containing further loops.
:::

:::readable MojoGrimoire.Check.LoopReplay.run MojoGrimoire.Check.LoopReplay.run_eq
Consequently the two ways of considering a block agree on its first
error or, if there is none, on its entire final state.
:::

```pins
MojoGrimoire.Check.LoopReplay.Replay 5734781906187597389

MojoGrimoire.Check.LoopReplay.remember 6515113151850418051

MojoGrimoire.Check.LoopReplay.save 3272787904642648118

MojoGrimoire.Check.LoopReplay.save_eq 8541017213032962121

MojoGrimoire.Check.LoopReplay.loop 17110112667549742309

MojoGrimoire.Check.LoopReplay.loop_eq 2137105951906004678

MojoGrimoire.Check.LoopReplay.resetChanges 5462459396446553661

MojoGrimoire.Check.LoopReplay.inScope 529809006235087917

MojoGrimoire.Check.LoopReplay.branches 15893886268474236707

MojoGrimoire.Check.LoopReplay.stmt 12935382485539769130

MojoGrimoire.Check.LoopReplay.scope 6387525217306192851

MojoGrimoire.Check.LoopReplay.block 4620497455199898938

MojoGrimoire.Check.LoopReplay.stmt_eq 17012635071141522291

MojoGrimoire.Check.LoopReplay.scope_eq 15217192597993516982

MojoGrimoire.Check.LoopReplay.block_eq 14263985246206051190

MojoGrimoire.Check.LoopReplay.run 4191167346868280354

MojoGrimoire.Check.LoopReplay.run_eq 16851783992063257710
```
