import VersoManual
import MojoGrimoire.Soundness.ScalarCallCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a call statement" =>

:::moduleDocs (fingerprint := "12939066731636509609")
:::

In a program of scalar functions, validating a call with no arguments reads the state of validation and changes nothing. Success finds the function that the call runs.

:::readable MojoGrimoire.Soundness.findStruct_nil MojoGrimoire.Soundness.findCallee_mem MojoGrimoire.Soundness.callSig_ok (fingerprint := "8164782743160146293")
A program with no structs declares no struct of any name. The function that a call names is then one of the program's functions, and the call's signature is that function's.
:::

:::readable MojoGrimoire.Soundness.checkCallExpr MojoGrimoire.Soundness.tempOrigin_call MojoGrimoire.Soundness.checkedScalarCall (fingerprint := "11250457310853201953")
A call with no arguments to a function that takes no parameters and returns no reference passes no argument, so it has nothing to check against a parameter, nothing to read again and nothing to change. A call to a name that no function declares, `len()` and `range()` included, is invalid. Such a call points into no temporary value, so the statement is valid exactly when the call is, and validating it reads the state.
:::

:::readable MojoGrimoire.Soundness.ScalarFunctions.callees MojoGrimoire.Soundness.checkedCallStmt (fingerprint := "2334832538425166573")
Every function of a program of scalar functions takes no parameters and returns no reference. A valid call statement keeps the frame and the state of every variable.
:::
