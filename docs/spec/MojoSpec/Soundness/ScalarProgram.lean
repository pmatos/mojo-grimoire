import VersoManual
import MojoGrimoire.Soundness.ScalarProgram
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions of the fragment" =>

:::moduleDocs (fingerprint := "8431374562521899471")
:::

A call in a function body of a program of the fragment of struct parameters runs no code of a struct, or constructs one. A call that runs none runs one of the program's functions, or, for a call of `len` when none has that name, the standard library's `len`. A function takes `Int` and `Bool` parameters, passed `read`, `var` or `mut`, and `read` struct parameters, and gives back a value of its result type, `None`, an `Int` or a `Bool`, never a reference.

:::readable MojoGrimoire.Soundness.ScalarCallee MojoGrimoire.Soundness.ScalarCallee.noOut (fingerprint := "2148165107205986368")
*Definition: the callee of a call.* The function that a call of `f` runs is one that the program declares under the name `f`, with scalar and struct parameters and no origin. The call runs no code of a struct, so no struct has the name `f`, and the call constructs nothing. Its parameters are none of them `out`.
:::

:::readable MojoGrimoire.Soundness.callsFreeArgs_eq_all MojoGrimoire.Soundness.callsFreeArgs_mem MojoGrimoire.Soundness.callsFree_call (fingerprint := "16485045484803820577")
The calls of a list of expressions run no code of a struct exactly when those of each expression run none. When the calls of a call run no code of a struct, neither does the call itself, nor the calls in any of its arguments.
:::

:::readable MojoGrimoire.Soundness.findStruct_free MojoGrimoire.Soundness.methodStruct_free MojoGrimoire.Soundness.findCallee_mem MojoGrimoire.Soundness.callSig_ok MojoGrimoire.Soundness.callSig_error (fingerprint := "10701320892564622537")
A call that runs no code of a struct names no struct, and, when it names a method `S.m`, the program declares no struct `S`. The function that such a call names is then one of the program's functions, and the call's signature is that function's. Such a call whose signature is not found runs no function of the program.
:::

:::readable MojoGrimoire.Soundness.lateGetter_free MojoGrimoire.Soundness.OpFunctions.callee (fingerprint := "18397615829119322869")
No getter of a struct is read late through a call that runs no code of a struct. In a program of the fragment of struct parameters, every function that such a call names is its callee in the sense above.
:::

:::readable MojoGrimoire.Soundness.OpFunctions.signature MojoGrimoire.Soundness.OpFunctions.result (fingerprint := "10460810262112506879")
The signature of such a call is that of its callee, and what a function gives back is `None`, an `Int` or a `Bool`.
:::

:::readable MojoGrimoire.Soundness.passedByValue_scalar MojoGrimoire.Soundness.passedByValue_byValue (fingerprint := "4520525272281848422")
A scalar parameter is passed by value unless it is `mut`.
:::
