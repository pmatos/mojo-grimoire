import VersoManual
import MojoGrimoire.Soundness.ScalarLen
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The standard library's `len`" =>

:::moduleDocs
:::

A call of `len` with one argument, when the program declares no struct and no function of that name, runs the standard library's `len`. Of an `Int`, a SIMD vector of width one, it gives `1`, and of a list the number of its elements. A place is located as an operand and read from its cell; any other argument is evaluated, the calls in it with their effects, and its value, a scalar, is destroyed, which changes nothing.

:::readable MojoGrimoire.Soundness.evalListArg_int
When every function is safe to call below the fuel and the store agrees with the frame of the variables, an argument of `len` that evaluates to an `Int` in each way an operand is evaluated gives an `Int`, and its evaluation overwrites the store for the variables.
:::

:::readable MojoGrimoire.Soundness.lenOf MojoGrimoire.Soundness.lenOf_executes MojoGrimoire.Soundness.evalCall_len MojoGrimoire.Soundness.lenOf_int MojoGrimoire.Soundness.ScalarEvaluation.len
*Definition: the length of a value.* An `Int` has the length `1`, a list the number of its elements, and no other value has a length. In a program that declares no struct and no function named `len`, whatever other structs it declares, the standard library's `len` of an argument whose evaluation, at every smaller fuel, reads a value that has a length and overwrites the store for the variables gives the length of that value, or nothing when the call is a statement, and overwrites the store for the caller's variables. As a value, an operand and a result, it is an `Int`.
:::

```pins
MojoGrimoire.Soundness.evalListArg_int 8914353446872234867

MojoGrimoire.Soundness.lenOf 3740703895110215931

MojoGrimoire.Soundness.lenOf_executes 9216743893240621045

MojoGrimoire.Soundness.evalCall_len 9618715410618399264

MojoGrimoire.Soundness.lenOf_int 16082796892295351658

MojoGrimoire.Soundness.ScalarEvaluation.len 16983656348274302469
```
