import VersoManual
import MojoGrimoire.Soundness.ScalarProgram
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions of scalar programs" =>

:::moduleDocs (fingerprint := "12437450840953325808")
:::

A program of scalar functions declares no struct. A call then runs one of its functions, or, for a call of `len` when none has that name, the standard library's `len`. A function takes `Int` and `Bool` parameters, passed `read`, `var` or `mut`, and gives back a value of its result type, `None`, an `Int` or a `Bool`, never a reference.

:::readable MojoGrimoire.Soundness.ScalarCallee (fingerprint := "3255491195634880690")
*Definition: the callee of a call.* The function that a call of `f` runs is one that the program declares under the name `f`, with scalar parameters and no origin. The program declares no struct, so none has the name `f`, and the call constructs nothing.
:::

:::readable MojoGrimoire.Soundness.findStruct_nil MojoGrimoire.Soundness.findCallee_mem MojoGrimoire.Soundness.callSig_ok MojoGrimoire.Soundness.callSig_error (fingerprint := "6973344123327259382")
A program with no structs declares no struct of any name. The function that a call names is then one of the program's functions, and the call's signature is that function's. A call whose signature is not found runs no function of the program.
:::

:::readable MojoGrimoire.Soundness.lateGetter_nil MojoGrimoire.Soundness.ScalarFunctions.callee (fingerprint := "13531860715934229276")
With no structs, no getter of a struct is read late through a call. In a program of scalar functions, every function that a call names is its callee in the sense above.
:::

:::readable MojoGrimoire.Soundness.ScalarFunctions.signature MojoGrimoire.Soundness.ScalarFunctions.refFree MojoGrimoire.Soundness.ScalarFunctions.result (fingerprint := "5736143112113663098")
The signature of such a call is that of its callee. A call therefore returns no reference, and what a function gives back is `None`, an `Int` or a `Bool`.
:::

:::readable MojoGrimoire.Soundness.passedByValue_scalar MojoGrimoire.Soundness.passedByValue_byValue (fingerprint := "4520525272281848422")
A scalar parameter is passed by value unless it is `mut`.
:::
