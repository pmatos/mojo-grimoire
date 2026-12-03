import VersoManual
import MojoGrimoire.Soundness.RunMain
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Running main and its final cleanup" =>

:::moduleDocs (fingerprint := "8189061475045830955")
:::

:::readable MojoGrimoire.Soundness.MainCall.runCatch MojoGrimoire.Soundness.MainCall.runScalarBody (fingerprint := "13289610401003794499")
After a scalar body falls through, the interpreter destroys its owned locals. If execution exhausts the budget, the function propagates that resource error through its exception handler.
:::

:::readable MojoGrimoire.Soundness.runMain_of_block (fingerprint := "9137168073324301759")
Running a parameterless main executes its block from empty storage, then destroys the remaining owned locals. If the block and its resulting cleanup are safe at every budget, running the actual program at any fuel and available stack depth has an allowed outcome.
:::
