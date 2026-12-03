import VersoManual
import MojoGrimoire.Soundness.ScalarControlEffect
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Executing joined branches and loop heads" =>

:::moduleDocs (fingerprint := "8976090429829423872")
:::

The initialization facts at a join must hold on every incoming path. A loop also needs head facts that remain true on each backedge.

:::readable MojoGrimoire.Soundness.ScalarWeaker.refl MojoGrimoire.Soundness.RunsScope.weaken (fingerprint := "2281627462695557007")
Each scalar frame satisfies its own initialization facts. A block which returns a stronger frame also satisfies a weaker description of the same outer bindings.
:::

:::readable MojoGrimoire.Soundness.scalarBranchEffects (fingerprint := "13611209919810158106")
The final frame of whichever branch runs satisfies the common initialization facts. The possible assignments include those of either branch.
:::

:::readable MojoGrimoire.Soundness.scalarLoopOnce MojoGrimoire.Soundness.scalarLoopTwice (fingerprint := "10585950166644082717")
If a first pass over the loop leaves its incoming head unchanged, that head supports all later iterations. Otherwise a second pass starts from the joined head and establishes the same facts at its exit. Both cases preserve the outer scope and the recorded assignment effects at any fuel or stack-depth budget.
:::
