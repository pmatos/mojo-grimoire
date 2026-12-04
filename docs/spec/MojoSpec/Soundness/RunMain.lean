import VersoManual
import MojoGrimoire.Soundness.RunMain
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Running main and its final cleanup" =>

:::moduleDocs (fingerprint := "8189061475045830955")
:::

A parameterless main starts with empty storage. Its local variables remain subject to destruction when control reaches the end of the function.

:::readable MojoGrimoire.Soundness.MainCall.runCatch MojoGrimoire.Soundness.MainCall.runScalarBody (fingerprint := "13289610401003794499")
After control reaches the end of a scalar body, the function destroys its owned locals. A resource error encountered during execution propagates to the caller.
:::

:::readable MojoGrimoire.Soundness.runMain_of_block (fingerprint := "9137168073324301759")
A run starts by executing the block and then destroying the remaining owned locals. If both stages are safe at every budget, running the program has an allowed outcome for every amount of fuel and available stack depth.
:::
