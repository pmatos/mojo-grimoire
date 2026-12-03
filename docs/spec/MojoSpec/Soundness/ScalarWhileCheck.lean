import VersoManual
import MojoGrimoire.Soundness.ScalarWhileCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking scalar while loops" =>

:::moduleDocs (fingerprint := "13180358046836711645")
:::

Validation of a scalar while loop may revisit its condition and body from the joined loop head.

:::readable MojoGrimoire.Soundness.CheckedScalarScope (fingerprint := "10733641111339490290")
The locals introduced by the body go out of scope at the end of each iteration. Its outer bindings retain the effects of assignments, satisfy the runtime frame, and preserve the flow phase and reachability.
:::

:::readable MojoGrimoire.Soundness.checkedWhileStmt (fingerprint := "5121285481830890252")
A valid loop has a Boolean condition and a valid body from the incoming scope. If validation repeats from a joined head, the second pass establishes the facts for later iterations. If it skips that pass, the loop-head comparison identifies the same outer bindings. The guarantees for the nested body therefore extend to the entire loop at every budget.
:::
