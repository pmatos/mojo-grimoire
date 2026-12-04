import VersoManual
import MojoGrimoire.Soundness.ScalarControlEffect
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Executing joined branches and loop heads" =>

:::moduleDocs (fingerprint := "15524228598443581806")
:::

:::readable MojoGrimoire.Soundness.ScalarWeaker.refl MojoGrimoire.Soundness.RunsScope.weaken MojoGrimoire.Soundness.ScalarChanges.congr (fingerprint := "4701550069806102476")
Each scalar frame satisfies its own initialization facts. A block which returns a stronger frame also satisfies a weaker description of the same outer bindings. Effects described by the same possible assignments are the same effects.
:::

:::readable MojoGrimoire.Soundness.scalarBranchEffects (fingerprint := "11360129029811652618")
Whichever branch the Boolean condition selects, its final frame satisfies the join of the two branches.
:::

:::readable MojoGrimoire.Soundness.scalarLoopOnce MojoGrimoire.Soundness.scalarLoopTwice (fingerprint := "17705520577504622876")
If the first validation of the loop leaves its incoming head unchanged, that head supports every later iteration. If validation visits the body again, the second execution starts from the joined head and reestablishes it. When every function is safe to call with less fuel, both cases preserve the outer scope at every fuel and available stack depth.
:::
