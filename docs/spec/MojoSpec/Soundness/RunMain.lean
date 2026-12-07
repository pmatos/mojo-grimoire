import VersoManual
import MojoGrimoire.Soundness.RunMain
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calling a function and running main" =>

:::moduleDocs (fingerprint := "10750004462498497525")
:::

A call binds the parameters of the function, runs its body, destroys the locals the body leaves, and then destroys what dies once the call returns. A run calls a parameterless `main` with no arguments, starting from empty storage, whether or not the program declares other functions.

:::readable MojoGrimoire.Soundness.MainCall.runCatch MojoGrimoire.Soundness.runBody_of_block (fingerprint := "7863482323697066391")
After control reaches the end of a body, the function destroys its owned locals and gives back nothing. A `return` gives back its value, and the function satisfies whatever the body promises for a `return`. A resource or bounds error encountered during execution propagates to the caller. Both stages need to be safe only at the fuel the body is given.
:::

:::readable MojoGrimoire.Soundness.callFun_of_body (fingerprint := "5545390825644898114")
A call is safe when binding its arguments, running the body from the variables they give, and destroying what dies once it returns are each safe at the fuel the call gives them.
:::

:::readable MojoGrimoire.Soundness.runMain_of_body (fingerprint := "12137682927481617192")
A run looks up `main` and, when it takes no parameters, runs its body from no variables. If the body is safe from empty storage at every budget, running the program has an allowed outcome for every amount of fuel and available stack depth, whatever other functions the program declares.
:::
