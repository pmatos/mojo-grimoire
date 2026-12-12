import VersoManual
import MojoGrimoire.Soundness.ScalarControl
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Execution of scalar branches and loops" =>

:::moduleDocs
:::

A branch executes the chosen arm. A while loop enters a fresh scope on each iteration and tests its condition again after the scope exits.

:::readable MojoGrimoire.Soundness.RunsScope MojoGrimoire.Soundness.RunsBlock.scoped MojoGrimoire.Soundness.RunsScope.dead
When every function is safe to call with less fuel, a nested block runs and its declarations leave scope when it ends. The outer cells retain the assignments made there, and no cell that the outer variables do not name changes. A join retains only the definite-initialization facts that hold on every path reaching that join. A `return` inside the block leaves it with a value of the result type. A block that cannot finish normally satisfies every description of its end.
:::

:::readable MojoGrimoire.Soundness.ValueOf.bool MojoGrimoire.Soundness.scalarCondition MojoGrimoire.Soundness.RunsScope.after MojoGrimoire.Soundness.RunsStmt.branch
A checked scalar condition produces a Boolean on success and overwrites the store for the variables, even when it calls functions. A block runs as well from every store that overwrites the one its frame was described in, so whichever branch runs, from the store that the condition leaves, supplies the shared postcondition on the outer frame. The branch statement can finish only if one of its branches can, and when it can, the variables after it have the names of those before it.
:::

:::readable MojoGrimoire.Soundness.execScalarWhile MojoGrimoire.Soundness.RunsStmt.loop
A loop tests its condition with the current fuel. The condition may call functions. Only a possible false result permits normal exit. When the result is true, the body runs in a fresh scope and restores the head invariant for the next iteration. This applies to every number of iterations and includes resource exhaustion and an index out of bounds. Each iteration changes no cell that the outer variables do not name, and a `return` from the body leaves the loop with it.
:::

```pins
MojoGrimoire.Soundness.RunsScope 4382432615688175098

MojoGrimoire.Soundness.RunsBlock.scoped 12414258569472641438

MojoGrimoire.Soundness.RunsScope.dead 3791347830453240246

MojoGrimoire.Soundness.ValueOf.bool 9719297626264811118

MojoGrimoire.Soundness.scalarCondition 13726344740259612019

MojoGrimoire.Soundness.RunsScope.after 15865930996710305009

MojoGrimoire.Soundness.RunsStmt.branch 6286471667142974040

MojoGrimoire.Soundness.execScalarWhile 2741589750242032803

MojoGrimoire.Soundness.RunsStmt.loop 17541713357458536237
```
