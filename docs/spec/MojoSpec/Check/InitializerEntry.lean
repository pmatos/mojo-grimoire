import VersoManual
import MojoGrimoire.Check.InitializerEntry
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validation of an explicit initializer" =>

:::moduleDocs
:::

Lifetime validation covers the explicit initializer selected for construction, even when no expression constructs the struct.

:::readable MojoGrimoire.Check.callSig_initializer
When a struct declares an initializer with `out self` first, a construction supplies arguments for the remaining parameters. The construction yields a value of the struct type.
:::

:::readable MojoGrimoire.Check.schedule_initializer MojoGrimoire.Check.initializer_action
A complete declaration order includes the initializer among the members of its struct. If that order is absent or incomplete, the default order places the initializer after the fields. Either way, its body participates in lifetime validation.
:::

:::readable MojoGrimoire.Check.checkInit_block MojoGrimoire.Check.initializerExitActive
Validation covers the initializer’s signature and then its block, starting with the parameters in scope. The result type is `None` with no reference origin. If control can reach the end of the block and there is no `break` or `continue` outside a loop, the bindings must satisfy the exit rules there.
:::

:::readable MojoGrimoire.Check.bodyStates_initializer MojoGrimoire.Check.paramState_notAlias MojoGrimoire.Check.checkBlock_step MojoGrimoire.Check.checkBlock_assignment MojoGrimoire.Check.exitOutside_assignment
When no later parameter is named `self`, the entry records end with `out self` of its declared struct type. It already holds a whole value exactly when the struct has no fields. No parameter is a local reference binding. Each statement begins with an empty record of changes and passes the resulting state to the remaining statements. An assignment introduces no loop exit.
:::

```pins
MojoGrimoire.Check.schedule_initializer 5493352215749070899

MojoGrimoire.Check.initializer_action 14603974140435815069

MojoGrimoire.Check.checkInit_block 8445229713501555012

MojoGrimoire.Check.initializerExitActive 16159987214784765179

MojoGrimoire.Check.bodyStates_initializer 11130399713939905409

MojoGrimoire.Check.paramState_notAlias 11921916551775314761

MojoGrimoire.Check.checkBlock_assignment 10400282294978383807

MojoGrimoire.Check.exitOutside_assignment 13204072994544219390

MojoGrimoire.Check.checkBlock_step 14637351320578101520

MojoGrimoire.Check.callSig_initializer 1340730305367178107
```
