import VersoManual
import MojoGrimoire.Soundness.ScalarCallValue
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Evaluating a call" =>

:::moduleDocs (fingerprint := "2242854092634800243")
:::

A call with no arguments runs the body of its function with less fuel, from no variables, and gives back what the body returns. As a statement it destroys that value; inside an expression it is the value of the call. Either way, when every function is safe to call with less fuel, the call keeps every cell of the store.

:::readable MojoGrimoire.Soundness.evalArgs_nil MojoGrimoire.Soundness.loadArgs_nil MojoGrimoire.Soundness.destroy_none MojoGrimoire.Soundness.destroy_returned (fingerprint := "10078061790722711572")
A call with no arguments evaluates and reads none. Destroying `None`, or any value that a function of the fragment gives back, changes nothing.
:::

:::readable MojoGrimoire.Soundness.evalCall_returns (fingerprint := "4507726183501158216")
When every function is safe to call with less fuel, calling a function with no parameters extends the store. Kept, its result is a value of the function's result type; discarded, it is destroyed, and the call yields `None`.
:::

:::readable MojoGrimoire.Soundness.evalResult_call MojoGrimoire.Soundness.ScalarEvaluation.call (fingerprint := "7643930238267491099")
The value of a call is the value of the function's result type that it gives back. As an operand, the call is that value itself, so no operand evaluated after it can change it before the operation reads it.
:::
