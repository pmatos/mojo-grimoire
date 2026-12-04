import VersoManual
import MojoGrimoire.Soundness.ScalarControlEffect
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Executing joined branches and loop heads" =>

:::moduleDocs (fingerprint := "8976090429829423872")
:::

:::readable MojoGrimoire.Soundness.ScalarWeaker.refl MojoGrimoire.Soundness.RunsScope.weaken (fingerprint := "2281627462695557007")
Each scalar frame satisfies its own initialization facts. A block which returns a stronger frame also satisfies a weaker description of the same outer bindings.
:::

:::readable MojoGrimoire.Soundness.scalarBranchEffects (fingerprint := "13611209919810158106")
Whichever branch the Boolean condition selects, its final frame satisfies the join of the two branches. The joined state records the possible assignments from either branch.
:::

:::readable MojoGrimoire.Soundness.scalarLoopOnce MojoGrimoire.Soundness.scalarLoopTwice (fingerprint := "10585950166644082717")
If the first validation of the loop leaves its incoming head unchanged, that head supports every later iteration. If validation visits the body again, the second execution starts from the joined head and reestablishes it. When every function is safe to call with less fuel, both cases preserve the outer scope at every fuel and available stack depth and give the assignment effects recorded at loop exit.
:::
