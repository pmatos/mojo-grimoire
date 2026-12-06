import VersoManual
import MojoGrimoire.Soundness.ScalarCallCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a call statement" =>

:::moduleDocs (fingerprint := "9481777139179584201")
:::

In a program of the fragment of list locals, validating a statement that calls a function with scalar arguments validates the call as an expression, which reads the state of validation and changes nothing but the changes it records. Success types the call.

:::readable MojoGrimoire.Soundness.tempOrigin_call MojoGrimoire.Soundness.checkSetterReads (fingerprint := "11616511876572699832")
A call to a function of a program of the fragment of list locals, whatever its arguments, points into no temporary value. Validating a call statement as the setter of a subscript, which an assignment to a subscript is made into, puts back the state it started from.
:::

:::readable MojoGrimoire.Soundness.checkedScalarCall (fingerprint := "516327836655881231")
In a scope of variables with ordinary names, each owned, `read` or `mut`, each an `Int` or a `Bool`, or a list of either when the function's list variables name it, validating a scalar call statement that avoids the list variables changes nothing but the changes it records, and a valid one gives the call a type.
:::

:::readable MojoGrimoire.Soundness.checkedCallStmt (fingerprint := "16905796849354508890")
A valid call statement that avoids the function's list variables, which discards what the call gives back, keeps the frame and the state of every variable, in either phase of validation, whether or not it is reachable.
:::
