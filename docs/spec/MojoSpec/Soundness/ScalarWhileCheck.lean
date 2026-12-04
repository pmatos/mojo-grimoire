import VersoManual
import MojoGrimoire.Soundness.ScalarWhileCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking scalar while loops" =>

:::moduleDocs (fingerprint := "18065637567108024081")
:::

:::readable MojoGrimoire.Soundness.CheckedScalarScope MojoGrimoire.Soundness.CheckedScalarScope.mode' MojoGrimoire.Soundness.CheckedScalarScope.runs MojoGrimoire.Soundness.checkLoop_same (fingerprint := "3982052020621363513")
The body of a loop removes its own locals. Its outer bindings retain the effects of assignments, satisfy the runtime frame, and preserve the phase and mode of validation. The code after it is reachable exactly when the code before it was and the body can finish normally. The comparison of the loop head with the end of the body only reads the validation state.
:::

:::readable MojoGrimoire.Soundness.checkedWhileStmt (fingerprint := "15134250462860604751")
A valid loop has a Boolean condition and a valid body from the incoming scope. A body that cannot finish normally runs at most once, and the validation state after the loop is the one before it. If validation repeats from a joined head, the second pass establishes the facts for later iterations. If it skips that pass, the loop-head comparison identifies the same outer bindings. The guarantees for the nested body therefore extend to the entire loop at every budget at which every function is safe to call with less fuel.
:::
