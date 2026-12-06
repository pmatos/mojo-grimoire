import VersoManual
import MojoGrimoire.Soundness.ScalarLen
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The standard library's `len`" =>

:::moduleDocs (fingerprint := "15949466658395020554")
:::

A call of `len` with one argument, when the program declares no function of that name, runs the standard library's `len`. Of an `Int`, a SIMD vector of width one, it gives `1`. A variable passed to it is read where it is; any other argument is evaluated, the calls in it with their effects, and its value, a scalar, is destroyed, which changes nothing.

:::readable MojoGrimoire.Soundness.evalListArg_int (fingerprint := "4419285299276361882")
When every function is safe to call below the fuel and the store agrees with the frame of the variables, the argument of `len`, a well-typed `Int` expression, gives an `Int`, and its evaluation overwrites the store for the variables.
:::

:::readable MojoGrimoire.Soundness.evalCall_len MojoGrimoire.Soundness.ScalarEvaluation.len (fingerprint := "9294588695160473275")
Under the same conditions, the standard library's `len` of a well-typed `Int` gives `1`, or nothing when the call is a statement, and overwrites the store for the caller's variables. Its value, its operand and its result are each an `Int`.
:::
