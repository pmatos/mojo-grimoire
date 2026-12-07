import VersoManual
import MojoGrimoire.Soundness.ScalarCallCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a call statement" =>

:::moduleDocs (fingerprint := "3087182006051716333")
:::

In a program of the fragment of struct parameters, validating a statement that calls a function validates the call as an expression, which reads the state of validation and changes nothing but the changes it records. Success types the call.

:::readable MojoGrimoire.Soundness.tempOrigin_call MojoGrimoire.Soundness.checkSetterReads (fingerprint := "9724229864926580761")
A call to a function of a program of the fragment of struct parameters that runs no code of a struct, whatever its arguments, points into no temporary value. Validating a call statement as the setter of a subscript, which an assignment to a subscript is made into, puts back the state it started from.
:::

:::readable MojoGrimoire.Soundness.checkedScalarCall (fingerprint := "16256828704173514766")
In a scope of variables with ordinary names, each owned, `read` or `mut`, each an `Int` or a `Bool`, a list of either when the function's list variables name it, or a struct when it is one of the function's struct parameters, which are `read`, validating a call statement whose call is an expression of the fragment that avoids the list variables changes nothing but the changes it records, and a valid one gives the call a type.
:::

:::readable MojoGrimoire.Soundness.checkedCallStmt (fingerprint := "7936519052033720718")
A valid statement whose call is an expression of the fragment and avoids the function's list variables, which discards what the call gives back, keeps the frame and the state of every variable, in either phase of validation, whether or not it is reachable.
:::
