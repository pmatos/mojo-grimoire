import VersoManual
import MojoGrimoire.Soundness.ScalarReturnCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a return" =>

:::moduleDocs (fingerprint := "16029561563967144338")
:::

A `return` must give a value of the body's result type, and a bare `return` belongs only in a body whose result type is `None`. Returning an owned local moves its value out, which changes only that local's initialization. Nothing after a `return` is reachable.

:::readable MojoGrimoire.Soundness.exitReads (fingerprint := "7768848823737349446")
Validating what the body leaves at a `return` changes nothing but the changes it records.
:::

:::readable MojoGrimoire.Soundness.transferVar MojoGrimoire.Soundness.setVar_layout (fingerprint := "9087769006381540120")
Moving an owned scalar out of its local gives the local's type and changes only that local, keeping its name, type and ownership, so the frame keeps its layout.
:::

:::readable MojoGrimoire.Soundness.ReturnChecked MojoGrimoire.Soundness.checkedReturnValue (fingerprint := "1561224378544238214")
In a program of the fragment of list locals, the value of `return e`, for a scalar `e` that avoids the function's list variables, has the result type: an owned variable is moved out, and any other value, a `read` or `mut` parameter or a call included, is read. The frame keeps its layout, and the phase and the mode of validation are unchanged.
:::

:::readable MojoGrimoire.Soundness.checkedRetStmt (fingerprint := "12088618432586250001")
A valid `return`, of a value that avoids the function's list variables, in a body with scalar parameters and no origin gives back a value of the body's result type, and nothing after it is reachable.
:::
