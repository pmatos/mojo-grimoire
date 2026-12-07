import VersoManual
import MojoGrimoire.Soundness.ScalarLen
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The standard library's `len`" =>

:::moduleDocs (fingerprint := "8221616979160253512")
:::

A call of `len` with one argument, when the program declares no struct and no function of that name, runs the standard library's `len`. Of an `Int`, a SIMD vector of width one, it gives `1`. A variable passed to it is read where it is; any other argument is evaluated, the calls in it with their effects, and its value, a scalar, is destroyed, which changes nothing.

:::readable MojoGrimoire.Soundness.evalListArg_int (fingerprint := "4419285299276361882")
When every function is safe to call below the fuel and the store agrees with the frame of the variables, the argument of `len`, a well-typed `Int` expression, gives an `Int`, and its evaluation overwrites the store for the variables.
:::

:::readable MojoGrimoire.Soundness.evalCall_len MojoGrimoire.Soundness.ScalarEvaluation.len (fingerprint := "267942328376721653")
Under the same conditions, in a program that declares no struct and no function named `len`, whatever other structs it declares, the standard library's `len` of a well-typed `Int` gives `1`, or nothing when the call is a statement, and overwrites the store for the caller's variables. As a value, an operand and a result, it is an `Int`.
:::
