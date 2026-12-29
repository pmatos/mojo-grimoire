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
reachable `break` exits and their error edges, and only the first supplies the events of the body.
The body starts on the true edge. Only a possible false edge or a reachable
`break` lets the loop finish.
:::

:::readable MojoGrimoire.Check.LoopReplay.inScope MojoGrimoire.Check.LoopReplay.branches MojoGrimoire.Check.LoopReplay.stmt MojoGrimoire.Check.LoopReplay.scope MojoGrimoire.Check.LoopReplay.block MojoGrimoire.Check.LoopReplay.stmt_eq MojoGrimoire.Check.LoopReplay.scope_eq MojoGrimoire.Check.LoopReplay.block_eq
A repeated visit respects the scopes of the original block. The
operand history starts afresh for each statement. A branch still
starts from the state after its condition, restricted to the edge
that leads to it. Its local variables
still end at the branch boundary, before the join merges the branches. The cases
of a `match` are visited as a protected body is, as a whole. These facts hold for every
statement, scope and block, including those containing further loops.
:::

:::readable MojoGrimoire.Check.LoopReplay.run MojoGrimoire.Check.LoopReplay.run_eq
In a sequence of declarations, the initializer sees every preceding
binding in scope. Its own variable enters only after the initializer.
If an initializer moves a value, the following declaration sees the
earlier variable in its new state.
Consequently the two ways of considering a block agree on its first
error or, if there is none, on its entire final state.
:::

```pins
MojoGrimoire.Check.LoopReplay.Replay 6953793709447558942

MojoGrimoire.Check.LoopReplay.remember 7739434737147124413

MojoGrimoire.Check.LoopReplay.save 8899993416260037077

MojoGrimoire.Check.LoopReplay.save_eq 8541017213032962121

MojoGrimoire.Check.LoopReplay.loop 500712089349342290

MojoGrimoire.Check.LoopReplay.loop_eq 2137105951906004678

MojoGrimoire.Check.LoopReplay.inScope 11768952419625080443

MojoGrimoire.Check.LoopReplay.branches 4405910840538266424

MojoGrimoire.Check.LoopReplay.stmt 11210930241182130563

MojoGrimoire.Check.LoopReplay.scope 17716462386666007514

MojoGrimoire.Check.LoopReplay.block 6451925484326451555

MojoGrimoire.Check.LoopReplay.stmt_eq 17012635071141522291

MojoGrimoire.Check.LoopReplay.scope_eq 15217192597993516982

MojoGrimoire.Check.LoopReplay.block_eq 14263985246206051190

MojoGrimoire.Check.LoopReplay.run 16354292356963850855

MojoGrimoire.Check.LoopReplay.run_eq 16851783992063257710
```
