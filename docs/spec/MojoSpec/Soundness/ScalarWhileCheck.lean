import VersoManual
import MojoGrimoire.Soundness.ScalarWhileCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking scalar while loops" =>

:::moduleDocs (fingerprint := "13180358046836711645")
:::

:::readable MojoGrimoire.Soundness.CheckedScalarScope (fingerprint := "10733641111339490290")
The body of a loop removes its own locals. Its outer bindings retain the effects of assignments, satisfy the runtime frame, and preserve the checker's phase and reachability.
:::

:::readable MojoGrimoire.Soundness.checkedWhileStmt (fingerprint := "5121285481830890252")
A successful flow check of a scalar while loop checks its Boolean condition and body from the incoming scope. If it visits them again from a joined head, the second body check supplies the execution proof for later iterations. If it skips that visit, the executable state comparison identifies the same outer variables. In both cases the loop is safe at every budget, assuming the nested scope satisfies its own statement proof.
:::
