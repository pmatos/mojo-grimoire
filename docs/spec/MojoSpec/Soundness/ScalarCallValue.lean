import VersoManual
import MojoGrimoire.Soundness.ScalarCallValue
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Evaluating a call" =>

:::moduleDocs (fingerprint := "14250178232447954528")
:::

A call of a function with scalar parameters evaluates its arguments, reads them into values, binds each parameter to a new cell of its own, runs the body of its function from those variables with less fuel, and gives back what the body returns. As a statement it destroys that value; inside an expression it is the value of the call. The cells of the parameters lie past every cell of the caller, so either way, when every function is safe to call with less fuel, the call keeps every cell of the store.

:::readable MojoGrimoire.Soundness.destroy_none MojoGrimoire.Soundness.destroy_returned MojoGrimoire.Soundness.madeBy_scalar (fingerprint := "17489504451176774065")
Destroying `None`, or any value that a function of the fragment gives back, changes nothing. A call to a function with scalar parameters makes no value for its evaluated arguments to destroy once it returns, since each is passed by value.
:::

:::readable MojoGrimoire.Soundness.evalCall_returns (fingerprint := "17061117975039026751")
When every function is safe to call with less fuel and the store agrees with the frame of the variables, a call to a function with scalar parameters, whose arguments run at their parameters' types, extends the store. Kept, its result is a value of the function's result type; discarded, it is destroyed, and the call yields `None`.
:::

:::readable MojoGrimoire.Soundness.evalResult_call MojoGrimoire.Soundness.ScalarEvaluation.call (fingerprint := "17434766266136647974")
Under the same conditions, the result of such a call is a value of the function's result type, and the call extends the store. Its value, its operand and its result are each of that type, and keep every cell of the store it starts from.
:::
