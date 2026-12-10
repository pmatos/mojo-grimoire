import VersoManual
import MojoGrimoire.Soundness.ScalarCallValue
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Evaluating a call" =>

:::moduleDocs
:::

A call of a function with scalar and struct parameters evaluates its arguments, left to right, reads them, from the store the last one leaves, into values or, for `mut` parameters, the cells of the variables passed and, for struct parameters, the cells of the temporaries its constructions were made in, binds each parameter to its cell, runs the body of its function from those variables with less fuel, and gives back what the body returns, once it has destroyed the temporaries. As a statement it destroys that value; inside an expression it is the value of the call. The cells of `read` and `var` parameters, temporaries included, lie past every cell of the caller, and those of `mut` parameters are the cells of distinct variables of the caller, the variables passed or those that the references passed point into, so either way, when every function is safe to call with less fuel, the call, once its arguments are evaluated, changes the caller's cells only in those of the variables passed `mut`, each from a scalar of the parameter's type to another. Its arguments may contain calls of their own, which change the cells of the variables they pass `mut`.

:::readable MojoGrimoire.Soundness.destroy_none MojoGrimoire.Soundness.destroy_returned MojoGrimoire.Soundness.argLocs_nodup
Destroying `None`, or any value that a function of the fragment gives back, changes nothing. The cells a call passes to `mut` parameters are pairwise distinct: the variables it passes reach distinct variables that may be changed, each bound in the cell of the variable it reaches, and a variable of a frame that may be changed shares its cell with no other variable that is no reference.
:::

:::readable MojoGrimoire.Soundness.mutBindings MojoGrimoire.Soundness.mutNames_root MojoGrimoire.Soundness.mutNames_bound MojoGrimoire.Soundness.mutBindings_sub
*Definition: the variables passed `mut`.* They are the variables of the caller whose names the call passes to its `mut` parameters. Each name a call passes `mut` is bound in the caller's frame, in the cell of the variable it reaches: itself, or the variable that a reference into a whole variable points into. That variable is no reference, is bound at the root of its cell, and may change. The variables passed `mut` are variables of the caller.
:::

:::readable MojoGrimoire.Soundness.Overwrites.back MojoGrimoire.Soundness.callFun_mut MojoGrimoire.Soundness.Overwrites.past
A cell of a store that holds a scalar after an overwrite of the store held a scalar of the same type before it, and changing cells past the end of the store keeps an overwrite of it one. When every function is safe to call with less fuel, calling a function on its arguments, read and passed one for each parameter, where each is an argument of its parameter, no cell is passed twice, the cells passed `mut` are cells of some variables in the store the caller had before its arguments, and the temporaries passed lie past that store, changes, of the cells of that store, only the cells passed `mut`: each goes from a scalar of its parameter's type to another, and every other cell keeps its contents. The function leaves a whole value in each temporary. The store only grows, and the call gives back a value of the function's result type when what it runs on return keeps the cells of that store so.
:::

:::readable MojoGrimoire.Soundness.evalCall_returns
When every function is safe to call with less fuel and the store agrees with the frame of the variables, a call to a function of the fragment, whose arguments run at their parameters' types, first evaluates its arguments, as the order of a call has it; the arguments overwrite the store for the caller's variables as any expression does; the call itself then changes, of the caller's cells, only those of the variables it passes `mut`, as above, and destroys the temporaries it made. Together, the call overwrites the store for the caller's variables. Kept, its result is a value of the function's result type; discarded, it is destroyed, and the call yields `None`.
:::

:::readable MojoGrimoire.Soundness.evalResult_call MojoGrimoire.Soundness.ScalarEvaluation.ofCall MojoGrimoire.Soundness.ScalarEvaluation.call
Under the same conditions, the result of such a call is a value of the function's result type, and the call overwrites the store for the caller's variables. A call that runs no code of a struct and whose result, at every fuel, is a value of a type and overwrites the store for the variables has its value, its operand and its result each of that type; so does a call of a function of the fragment, at the function's result type.
:::

```pins
MojoGrimoire.Soundness.destroy_none 12232241161803243701

MojoGrimoire.Soundness.destroy_returned 1292144720838314547

MojoGrimoire.Soundness.argLocs_nodup 4616438370586550220

MojoGrimoire.Soundness.mutBindings 9737005024039830801

MojoGrimoire.Soundness.mutNames_root 3270529955889844700

MojoGrimoire.Soundness.mutNames_bound 10962142850409225135

MojoGrimoire.Soundness.mutBindings_sub 8746698021133802781

MojoGrimoire.Soundness.Overwrites.back 10214088841469720981

MojoGrimoire.Soundness.callFun_mut 13558481285885053593

MojoGrimoire.Soundness.Overwrites.past 15482839466427167977

MojoGrimoire.Soundness.evalCall_returns 16379727497899600602

MojoGrimoire.Soundness.evalResult_call 13110420949594520384

MojoGrimoire.Soundness.ScalarEvaluation.ofCall 6395152165828131719

MojoGrimoire.Soundness.ScalarEvaluation.call 14370176698373019544
```
