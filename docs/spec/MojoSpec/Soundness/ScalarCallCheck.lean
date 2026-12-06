import VersoManual
import MojoGrimoire.Soundness.ScalarCallCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a call statement" =>

:::moduleDocs (fingerprint := "18063666373612974761")
:::

In a program of scalar functions, validating a statement that calls a function with scalar arguments validates the call as an expression, which reads the state of validation and changes nothing but the changes it records. Success types the call.

:::readable MojoGrimoire.Soundness.tempOrigin_call MojoGrimoire.Soundness.checkSetterReads (fingerprint := "10738805891231407552")
A call to a function of a program of scalar functions, whatever its arguments, points into no temporary value. Validating a call statement as the setter of a subscript, which an assignment to a subscript is made into, puts back the state it started from.
:::

:::readable MojoGrimoire.Soundness.checkedScalarCall (fingerprint := "13616525101734367036")
In a scope of `Int` and `Bool` variables with ordinary names, each owned, `read` or `mut`, validating a scalar call statement changes nothing but the changes it records, and a valid one gives the call a type.
:::

:::readable MojoGrimoire.Soundness.checkedCallStmt (fingerprint := "15540080473419884693")
A valid call statement, which discards what the call gives back, keeps the frame and the state of every variable, in either phase of validation, whether or not it is reachable.
:::
