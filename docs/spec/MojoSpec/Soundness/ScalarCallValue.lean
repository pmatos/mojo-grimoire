import VersoManual
import MojoGrimoire.Soundness.ScalarCallValue
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Evaluating a call" =>

:::moduleDocs (fingerprint := "5478033144643625281")
:::

A call of a function with scalar parameters evaluates its arguments, reads them into values or, for `mut` parameters, the cells of the variables passed, binds each parameter to its cell, runs the body of its function from those variables with less fuel, and gives back what the body returns. As a statement it destroys that value; inside an expression it is the value of the call. The cells of `read` and `var` parameters lie past every cell of the caller, and those of `mut` parameters are the cells of distinct variables of the caller, so either way, when every function is safe to call with less fuel, the call, once its arguments are evaluated, changes the caller's cells only in those of the variables passed `mut`, each from a scalar of the parameter's type to another. Its arguments may contain calls of their own, which change the cells of the variables they pass `mut`.

:::readable MojoGrimoire.Soundness.destroy_none MojoGrimoire.Soundness.destroy_returned MojoGrimoire.Soundness.madeBy_scalar MojoGrimoire.Soundness.argLocs_nodup (fingerprint := "12666146407058205784")
Destroying `None`, or any value that a function of the fragment gives back, changes nothing. A call to a function with scalar parameters makes no value for its evaluated arguments to destroy once it returns, since each is passed by value or is a variable's own cell. The cells it passes to `mut` parameters are pairwise distinct: it passes distinct variables, and distinct variables of a frame have distinct cells.
:::

:::readable MojoGrimoire.Soundness.mutBindings MojoGrimoire.Soundness.mutNames_bound MojoGrimoire.Soundness.mutBindings_sub (fingerprint := "18231057009900051331")
*Definition: the variables passed `mut`.* They are the variables of the caller whose names the call passes to its `mut` parameters. Each name a call passes `mut` is bound in the caller's frame, and the variables passed `mut` are variables of the caller.
:::

:::readable MojoGrimoire.Soundness.callFun_mut (fingerprint := "9491776134347391043")
When every function is safe to call with less fuel, calling a function with scalar parameters on its arguments, read and passed one for each parameter, where each is a value of its parameter's type or, for a `mut` parameter, the root of the cell of a variable holding a scalar of the type, no cell is passed twice, and the cells passed are those of some variables, changes, of the cells of the store it starts from, only the cells passed: each goes from a scalar of its parameter's type to another, and every other cell keeps its contents. The store only grows, and the call gives back a value of the function's result type when what it runs on return keeps the store.
:::

:::readable MojoGrimoire.Soundness.evalCall_returns (fingerprint := "1757531193453911481")
When every function is safe to call with less fuel and the store agrees with the frame of the variables, a call to a function with scalar parameters, whose arguments run at their parameters' types, first evaluates its arguments, which overwrite the store for the caller's variables as any expression does; the call itself then changes only the cells of the variables it passes `mut`, as above. Together, the call overwrites the store for the caller's variables. Kept, its result is a value of the function's result type; discarded, it is destroyed, and the call yields `None`.
:::

:::readable MojoGrimoire.Soundness.evalResult_call MojoGrimoire.Soundness.ScalarEvaluation.call (fingerprint := "1671147639287297832")
Under the same conditions, the result of such a call is a value of the function's result type, and the call overwrites the store for the caller's variables. Its value, its operand and its result are each of that type.
:::
