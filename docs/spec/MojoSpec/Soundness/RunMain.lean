import VersoManual
import MojoGrimoire.Soundness.RunMain
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calling a function and running main" =>

:::moduleDocs (fingerprint := "5202589892537999008")
:::

A call binds the parameters of the function, runs its body, destroys the locals the body leaves, and then destroys what dies once the call returns. A run calls a parameterless `main` with no arguments, starting from empty storage, whether or not the program declares other functions.

:::readable MojoGrimoire.Soundness.MainCall.runCatch MojoGrimoire.Soundness.runBody_of_block (fingerprint := "10749575754018994753")
After control reaches the end of a body, the function destroys its owned locals and gives back nothing. A resource error encountered during execution propagates to the caller. Both stages need to be safe only at the fuel the body is given.
:::

:::readable MojoGrimoire.Soundness.callFun_of_body (fingerprint := "16918251084484413483")
A call is safe when binding its arguments, running the body from the variables they give, and destroying what dies once it returns are each safe at the fuel the call gives them.
:::

:::readable MojoGrimoire.Soundness.runMain_of_body MojoGrimoire.Soundness.runMain_of_block (fingerprint := "5817492538036534466")
A run looks up `main` and, when it takes no parameters, runs its body from no variables. If the body is safe from empty storage at every budget, running the program has an allowed outcome for every amount of fuel and available stack depth, whatever other functions the program declares. A body and a final cleanup that are each safe at every budget make the body safe.
:::
