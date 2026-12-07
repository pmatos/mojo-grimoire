import VersoManual
import MojoGrimoire.Soundness.ScalarProgram
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions of the fragment" =>

:::moduleDocs (fingerprint := "3688394149977048919")
:::

No call in a function body of a program of the fragment of list locals runs code of a struct. Such a call then runs one of its functions, or, for a call of `len` when none has that name, the standard library's `len`. A function takes `Int` and `Bool` parameters, passed `read`, `var` or `mut`, and gives back a value of its result type, `None`, an `Int` or a `Bool`, never a reference.

:::readable MojoGrimoire.Soundness.ScalarCallee (fingerprint := "1445465872835885319")
*Definition: the callee of a call.* The function that a call of `f` runs is one that the program declares under the name `f`, with scalar parameters and no origin. The call runs no code of a struct, so no struct has the name `f`, and the call constructs nothing.
:::

:::readable MojoGrimoire.Soundness.callsFreeArgs_eq_all MojoGrimoire.Soundness.callsFreeArgs_mem MojoGrimoire.Soundness.callsFree_call (fingerprint := "16485045484803820577")
The calls of a list of expressions run no code of a struct exactly when those of each expression run none. When the calls of a call run no code of a struct, neither does the call itself, nor the calls in any of its arguments.
:::

:::readable MojoGrimoire.Soundness.findStruct_free MojoGrimoire.Soundness.methodStruct_free MojoGrimoire.Soundness.findCallee_mem MojoGrimoire.Soundness.callSig_ok MojoGrimoire.Soundness.callSig_error (fingerprint := "10701320892564622537")
A call that runs no code of a struct names no struct, and, when it names a method `S.m`, the program declares no struct `S`. The function that such a call names is then one of the program's functions, and the call's signature is that function's. Such a call whose signature is not found runs no function of the program.
:::

:::readable MojoGrimoire.Soundness.lateGetter_free MojoGrimoire.Soundness.ListFunctions.callee (fingerprint := "7110176955059159586")
No getter of a struct is read late through a call that runs no code of a struct. In a program of the fragment of list locals, every function that such a call names is its callee in the sense above.
:::

:::readable MojoGrimoire.Soundness.ListFunctions.signature MojoGrimoire.Soundness.ListFunctions.refFree MojoGrimoire.Soundness.ListFunctions.result (fingerprint := "12546767316693979551")
The signature of such a call is that of its callee. Such a call therefore returns no reference, and what a function gives back is `None`, an `Int` or a `Bool`.
:::

:::readable MojoGrimoire.Soundness.passedByValue_scalar MojoGrimoire.Soundness.passedByValue_byValue (fingerprint := "4520525272281848422")
A scalar parameter is passed by value unless it is `mut`.
:::
