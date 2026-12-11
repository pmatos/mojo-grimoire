import VersoManual
import MojoGrimoire.Soundness.Execution
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Stateful execution at every budget" =>

:::moduleDocs
:::

Execution may change the store and consume fuel. A successful nested operation returns the stack levels reserved for it.

:::readable MojoGrimoire.Soundness.ExecResult MojoGrimoire.Soundness.Executes MojoGrimoire.Soundness.Executes.run
A computation that finishes restores the starting stack depth and satisfies its postcondition on the result and final store. One that leaves early with a `return` satisfies a separate postcondition on the returned result and the store, which by default rules a `return` out. Reaching the fuel or stack limit, or an index out of bounds, may stop it at an earlier step. This applies at every starting depth, including the actual depth of the input machine.
:::

:::readable MojoGrimoire.Soundness.Executes.pure MojoGrimoire.Soundness.Executes.out MojoGrimoire.Soundness.Executes.outOfBounds MojoGrimoire.Soundness.ReadOnly.executes
Returning a value preserves the store. A read-only computation gives its specified value if it finishes. Exhaustion and an index out of bounds satisfy any postcondition that constrains only successful executions.
:::

:::readable MojoGrimoire.Soundness.Executes.bind MojoGrimoire.Soundness.ReadOnly.bindExec MojoGrimoire.Soundness.Executes.weaken MojoGrimoire.Soundness.Executes.nested
Sequencing passes the changed store to the next computation. A read-only prefix passes its original machine. A nested call returns its borrowed levels upon success. A successful result also satisfies any consequence of its postcondition.
:::

:::readable MojoGrimoire.Soundness.Executes.returned MojoGrimoire.Soundness.Executes.mono MojoGrimoire.Soundness.Executes.noReturn
Leaving with a `return` satisfies the postcondition for a `return`. Consequences of both postconditions follow from them, and a computation that never returns satisfies every postcondition for a `return`.
:::

:::readable MojoGrimoire.Soundness.Executes.unnested MojoGrimoire.Soundness.Executes.unmap
A postcondition for charging a fixed stack depth also holds for the body at the depth left available. A postcondition after transforming a result by a pure function holds on the original result with that transformation included in the postcondition.
:::

:::readable MojoGrimoire.Soundness.runTryCatch MojoGrimoire.Soundness.Executes.iterate
A computation that catches a signal runs its body, and its handler on the signal that stops the body. An iteration of a loop's body that no `break` or `continue` leaves meets what the body meets, and goes on to the loop's next test.
:::

```pins
MojoGrimoire.Soundness.ExecResult 3591116539357435225

MojoGrimoire.Soundness.Executes 10831451413148273449

MojoGrimoire.Soundness.Executes.run 10755788280239430379

MojoGrimoire.Soundness.Executes.pure 3967381692450095613

MojoGrimoire.Soundness.Executes.out 17283656400238340353

MojoGrimoire.Soundness.Executes.outOfBounds 2819807075744854742

MojoGrimoire.Soundness.ReadOnly.executes 8051680753895755615

MojoGrimoire.Soundness.Executes.bind 2631269618105156427

MojoGrimoire.Soundness.ReadOnly.bindExec 18212059405333621180

MojoGrimoire.Soundness.Executes.weaken 10170321209390000384

MojoGrimoire.Soundness.Executes.nested 17528364509741053800

MojoGrimoire.Soundness.Executes.returned 17244511649568291218

MojoGrimoire.Soundness.Executes.mono 1902823183221942659

MojoGrimoire.Soundness.Executes.noReturn 8682763514106039016

MojoGrimoire.Soundness.Executes.unnested 2701912069678875375

MojoGrimoire.Soundness.Executes.unmap 5299945144626813008

MojoGrimoire.Soundness.runTryCatch 13639833508245477965

MojoGrimoire.Soundness.Executes.iterate 4308942490866211831
```
