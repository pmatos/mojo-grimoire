import VersoManual
import MojoGrimoire.Soundness.ScalarCallCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a call statement" =>

:::moduleDocs (fingerprint := "4258903106869935973")
:::

In a program of scalar functions, validating a call with no arguments reads the state of validation and changes nothing. Success finds the function that the call runs.

:::readable MojoGrimoire.Soundness.findStruct_nil MojoGrimoire.Soundness.findCallee_mem MojoGrimoire.Soundness.callSig_ok (fingerprint := "8164782743160146293")
A program with no structs declares no struct of any name. The function that a call names is then one of the program's functions, and the call's signature is that function's.
:::

:::readable MojoGrimoire.Soundness.checkCallExpr MojoGrimoire.Soundness.tempOrigin_call MojoGrimoire.Soundness.checkedScalarCall (fingerprint := "14340377371749619064")
A call with no arguments to a function that takes no parameters and returns no reference passes no argument, so it has nothing to check against a parameter, nothing to read again and nothing to change. A call to a name that no function declares, `len()` and `range()` included, is invalid. Such a call points into no temporary value, so validating the statement, when it succeeds, reads the state and finds the function.
:::

:::readable MojoGrimoire.Soundness.ScalarFunctions.callees MojoGrimoire.Soundness.checkedCallStmt (fingerprint := "4189768145556421524")
In a program of scalar functions, the function that a call runs takes no parameters and returns no reference. A valid call statement, which discards what the call gives back, keeps the frame and the state of every variable, in either phase of validation, whether or not it is reachable.
:::
