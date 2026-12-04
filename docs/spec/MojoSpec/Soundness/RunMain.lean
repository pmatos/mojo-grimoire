import VersoManual
import MojoGrimoire.Soundness.RunMain
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Running main and its final cleanup" =>

:::moduleDocs (fingerprint := "17141475760660351728")
:::

A parameterless main starts with empty storage, whether or not the program declares other functions. Its local variables remain subject to destruction when control reaches the end of the function.

:::readable MojoGrimoire.Soundness.MainCall.runCatch MojoGrimoire.Soundness.MainCall.runScalarBody (fingerprint := "15546743577686473589")
After control reaches the end of a scalar body, the function destroys its owned locals. A resource error encountered during execution propagates to the caller.
:::

:::readable MojoGrimoire.Soundness.runMain_of_block (fingerprint := "12194509274957109810")
A run looks up `main` and, when it takes no parameters, starts by executing its body and then destroying the remaining owned locals. If both stages are safe at every budget, running the program has an allowed outcome for every amount of fuel and available stack depth, whatever other functions the program declares.
:::
