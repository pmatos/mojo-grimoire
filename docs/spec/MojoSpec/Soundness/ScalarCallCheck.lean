import VersoManual
import MojoGrimoire.Soundness.ScalarCallCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a call statement" =>

:::moduleDocs (fingerprint := "10106514234117771541")
:::

In a program of scalar functions, validating a statement that calls a function with no arguments validates the call as an expression, which reads the state of validation and changes nothing. Success finds the function that the call runs.

:::readable MojoGrimoire.Soundness.tempOrigin_call MojoGrimoire.Soundness.checkedScalarCall (fingerprint := "6387350453072688015")
Such a call points into no temporary value, so validating the statement, when it succeeds, reads the state and finds the function that the call runs.
:::

:::readable MojoGrimoire.Soundness.checkedCallStmt (fingerprint := "14841292240956781053")
A valid call statement, which discards what the call gives back, keeps the frame and the state of every variable, in either phase of validation, whether or not it is reachable.
:::
