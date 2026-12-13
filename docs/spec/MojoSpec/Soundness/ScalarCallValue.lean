import VersoManual
import MojoGrimoire.Soundness.ScalarCallValue
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Evaluating a call" =>

:::moduleDocs
:::

A call evaluates arguments from left to right and reads them from the store the last one leaves. It binds parameters, runs the body with less fuel, and destroys any argument temporaries. As a statement it destroys the returned value. Inside an expression that value is the result. Calling the function can change only the caller's mutable arguments, though evaluating the arguments may itself make calls that change other cells.

:::readable MojoGrimoire.Soundness.destroy_none MojoGrimoire.Soundness.destroy_returned MojoGrimoire.Soundness.argLocs_nodup
Destroying `None`, or any value that a function of the fragment gives back, changes nothing. The cells a call passes to `mut` parameters are pairwise distinct: the variables it passes reach distinct variables that may be changed, each bound in the cell of the variable it reaches, and a variable of a frame that may be changed shares its cell with no other variable that is no reference.
:::

:::readable MojoGrimoire.Soundness.mutBindings MojoGrimoire.Soundness.mutNames_root MojoGrimoire.Soundness.mutNames_bound MojoGrimoire.Soundness.mutBindings_sub
*Definition: the variables passed `mut`.* They are the variables of the caller whose names the call passes to its `mut` parameters. Each name a call passes `mut` is bound in the caller's frame, in the cell of the variable it reaches: itself, or the variable that a reference into a whole variable points into. That variable is bound at the root of its cell, and its access is not `read`. The variables passed `mut` are variables of the caller.
:::

:::readable MojoGrimoire.Soundness.callFun_mut
For the call rule here, the signature has no list or `out` parameter. Suppose ordinary functions and eligible initializers in a valid program are safe to call with less fuel, the caller's variables are already allocated before argument evaluation, and each parameter receives an argument of its type. Mutable places are distinct. Each names a caller variable and therefore lies in the original store. Temporaries are distinct and lie beyond it. Read-only borrows of a struct cell may overlap. The function can change only the mutable places in the original store, preserving the scalar type of each. It leaves a whole value in each temporary. The store can only grow, and the result has the declared type when the work on return respects the same restrictions on the original cells.
:::

:::readable MojoGrimoire.Soundness.evalCall_returns
When both kinds of call are safe with less fuel and the store agrees with the frame of the variables, a call to a function of the fragment, whose arguments run at their parameters' types, first evaluates its arguments, as the order of a call has it; the arguments overwrite the store for the caller's variables as any expression does; the call itself then changes, of the caller's cells, only those of the variables it passes `mut`, as above, and destroys the temporaries it made. Together, the call overwrites the store for the caller's variables. Kept, its result is a value of the function's result type; discarded, it is destroyed, and the call yields `None`.
:::

:::readable MojoGrimoire.Soundness.CallRunsAt
At every positive call budget allowed by the frame, the call must return a result of the required kind and respect the field permissions if it finishes. Evaluating a call as a result costs one additional step. This applies both to ordinary functions and to the two forms of construction.
:::

:::readable MojoGrimoire.Soundness.evalResult_call MojoGrimoire.Soundness.ScalarEvaluation.ofCall MojoGrimoire.Soundness.ScalarEvaluation.call
Under the same conditions, the result of such a call is a value of the function's result type, and the call overwrites the store for the caller's variables. More generally, suppose a call that runs no code of a struct gives a typed result and respects the permitted field writes at every smaller positive fuel. Its value, operand and result then have that type and respect those same permissions.
:::

```pins
MojoGrimoire.Soundness.destroy_none 12232241161803243701

MojoGrimoire.Soundness.destroy_returned 1292144720838314547

MojoGrimoire.Soundness.argLocs_nodup 16744153464989000837

MojoGrimoire.Soundness.mutBindings 9737005024039830801

MojoGrimoire.Soundness.mutNames_root 1237301104261334419

MojoGrimoire.Soundness.mutNames_bound 2081216839350334173

MojoGrimoire.Soundness.mutBindings_sub 8746698021133802781

MojoGrimoire.Soundness.callFun_mut 3098035177186665906

MojoGrimoire.Soundness.evalCall_returns 7847701369400004971

MojoGrimoire.Soundness.evalResult_call 2599942749312009464

MojoGrimoire.Soundness.ScalarEvaluation.ofCall 7325042348511477802

MojoGrimoire.Soundness.ScalarEvaluation.call 6369181269878700435

MojoGrimoire.Soundness.CallRunsAt 13206263717296650754
```
