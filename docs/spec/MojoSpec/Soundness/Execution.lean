import VersoManual
import MojoGrimoire.Soundness.Execution
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Stateful execution at every budget" =>

:::moduleDocs (fingerprint := "4319244136056631506")
:::

Execution may change the store and consume fuel. A successful nested operation returns the stack levels reserved for it.

:::readable MojoGrimoire.Soundness.ExecResult MojoGrimoire.Soundness.Executes MojoGrimoire.Soundness.Executes.run (fingerprint := "6178237548241823993")
A computation that finishes restores the starting stack depth and satisfies its postcondition on the result and final store. One that leaves early with a `return` satisfies a separate postcondition on the returned result and the store, which by default rules a `return` out. Reaching the fuel or stack limit, or an index out of bounds, may stop it at an earlier step. This applies at every starting depth, including the actual depth of the input machine.
:::

:::readable MojoGrimoire.Soundness.Executes.pure MojoGrimoire.Soundness.Executes.out MojoGrimoire.Soundness.Executes.outOfBounds MojoGrimoire.Soundness.ReadOnly.executes (fingerprint := "9550676233098869902")
Returning a value preserves the store. A read-only computation gives its specified value if it finishes. Exhaustion and an index out of bounds satisfy any postcondition that constrains only successful executions.
:::

:::readable MojoGrimoire.Soundness.Executes.bind MojoGrimoire.Soundness.ReadOnly.bindExec MojoGrimoire.Soundness.Executes.weaken MojoGrimoire.Soundness.Executes.nested (fingerprint := "3910523480316902540")
Sequencing passes the changed store to the next computation. A read-only prefix passes its original machine. A nested call returns its borrowed levels upon success. A successful result also satisfies any consequence of its postcondition.
:::

:::readable MojoGrimoire.Soundness.Executes.returned MojoGrimoire.Soundness.Executes.mono MojoGrimoire.Soundness.Executes.noReturn (fingerprint := "17605883564956982633")
Leaving with a `return` satisfies the postcondition for a `return`. Consequences of both postconditions follow from them, and a computation that never returns satisfies every postcondition for a `return`.
:::

:::readable MojoGrimoire.Soundness.Executes.unnested MojoGrimoire.Soundness.Executes.unmap (fingerprint := "6406540251873631576")
A postcondition for charging a fixed stack depth also holds for the body at the depth left available. A postcondition after transforming a result by a pure function holds on the original result with that transformation included in the postcondition.
:::
