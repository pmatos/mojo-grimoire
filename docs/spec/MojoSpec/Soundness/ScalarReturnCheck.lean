import VersoManual
import MojoGrimoire.Soundness.ScalarReturnCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a return" =>

:::moduleDocs (fingerprint := "1398719810907005435")
:::

A `return` must give a value of the body's result type, and a bare `return` belongs only in a body whose result type is `None`. Returning an owned local moves its value out, which changes only that local's initialization. Nothing after a `return` is reachable.

:::readable MojoGrimoire.Soundness.CheckDoes (fingerprint := "3611229816296738960")
A postcondition `Q` holds of a validation step `x` from the state `s` when every successful run of `x` from `s` gives a result and a state that satisfy `Q`.
:::

:::readable MojoGrimoire.Soundness.CheckDoes.ofReads MojoGrimoire.Soundness.CheckDoes.bind MojoGrimoire.Soundness.CheckDoes.catchAll MojoGrimoire.Soundness.CheckDoes.never (fingerprint := "8801840180202522344")
A step that only reads satisfies what it gives at its starting state. Two steps in sequence satisfy what the second gives from every outcome of the first. A step with a handler for its errors satisfies what both the step and the handler give. A step that never succeeds satisfies every postcondition.
:::

:::readable MojoGrimoire.Soundness.CheckReads.forIn_unit MojoGrimoire.Soundness.exitReads (fingerprint := "14601915274622685413")
A loop whose body only reads leaves the state unchanged, and so does the validation of what the body leaves at a `return`.
:::

:::readable MojoGrimoire.Soundness.readPlaceAs MojoGrimoire.Soundness.transferVar MojoGrimoire.Soundness.setVar_layout (fingerprint := "259264253830354527")
Reading an owned scalar local gives its type and keeps the state; where ownership is validated, the local is initialized. Moving an owned scalar out of its local gives the local's type and changes only that local, keeping its name, type and ownership, so the frame keeps its layout.
:::

:::readable MojoGrimoire.Soundness.copyLastDoes (fingerprint := "14504929588064842251")
A retry after a failed copy check rejects in every case.
:::

:::readable MojoGrimoire.Soundness.ReturnChecked MojoGrimoire.Soundness.checkedReturnValue (fingerprint := "11422193662170345486")
The value of `return e`, for a scalar `e`, has the result type: an owned local is moved out, and any other value is read. The frame keeps its layout, and the phase and the mode of validation are unchanged.
:::

:::readable MojoGrimoire.Soundness.checkedRetStmt (fingerprint := "387310010691113232")
A valid `return` in a body with no parameters and no origin gives back a value of the body's result type, and nothing after it is reachable.
:::
