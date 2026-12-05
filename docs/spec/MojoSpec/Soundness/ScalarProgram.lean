import VersoManual
import MojoGrimoire.Soundness.ScalarProgram
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions of scalar programs" =>

:::moduleDocs (fingerprint := "18274358481360242790")
:::

A program of scalar functions declares no struct. A call with no arguments then runs one of its functions, which takes no parameters and gives back a value of its result type, `None`, an `Int` or a `Bool`, never a reference.

:::readable MojoGrimoire.Soundness.ScalarCallee (fingerprint := "5458086334414910593")
*Definition: the callee of a call.* The function that a call `f()` runs is one that the program declares under the name `f`, with no parameters and no origin. No struct has that name, so the call constructs nothing and reads no getter late.
:::

:::readable MojoGrimoire.Soundness.findStruct_nil MojoGrimoire.Soundness.findCallee_mem MojoGrimoire.Soundness.callSig_ok (fingerprint := "8164782743160146293")
A program with no structs declares no struct of any name. The function that a call names is then one of the program's functions, and the call's signature is that function's.
:::

:::readable MojoGrimoire.Soundness.ScalarFunctions.callees MojoGrimoire.Soundness.lateGetter_nil MojoGrimoire.Soundness.ScalarFunctions.callee (fingerprint := "3165614624128292281")
In a program of scalar functions, the function that a call runs takes no parameters and has no origin. No getter is read late through a call, so every function that a call names is its callee in the sense above.
:::

:::readable MojoGrimoire.Soundness.ScalarFunctions.signature MojoGrimoire.Soundness.ScalarFunctions.refFree MojoGrimoire.Soundness.ScalarFunctions.result (fingerprint := "5635104260074335256")
The signature of such a call has no parameters and no origin, and its result type is the function's. A call therefore returns no reference, and what it gives back is `None`, an `Int` or a `Bool`.
:::
