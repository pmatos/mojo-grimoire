import VersoManual
import MojoGrimoire.Soundness.Execution
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Stateful execution at every budget" =>

:::moduleDocs (fingerprint := "10712011780416949141")
:::

Execution may change the store and consume fuel. A successful nested operation returns the stack levels reserved for it.

:::readable MojoGrimoire.Soundness.ExecResult MojoGrimoire.Soundness.Executes MojoGrimoire.Soundness.Executes.run (fingerprint := "11424822120424006178")
A computation that finishes restores the starting stack depth and satisfies its postcondition on the result and final store. Reaching the fuel or stack limit may stop it at an earlier step. This applies at every starting depth, including the actual depth of the input machine.
:::

:::readable MojoGrimoire.Soundness.Executes.pure MojoGrimoire.Soundness.Executes.out MojoGrimoire.Soundness.ReadOnly.executes (fingerprint := "6159149061270149485")
Returning a value preserves the store. A read-only computation gives its specified value if it finishes. Exhaustion can satisfy any postcondition that constrains only successful executions.
:::

:::readable MojoGrimoire.Soundness.Executes.bind MojoGrimoire.Soundness.ReadOnly.bindExec MojoGrimoire.Soundness.Executes.weaken MojoGrimoire.Soundness.Executes.nested (fingerprint := "2590403581680366922")
Sequencing passes the changed store to the next computation. A read-only prefix passes its original machine. A nested call returns its borrowed levels upon success. A successful result also satisfies any consequence of its postcondition.
:::
