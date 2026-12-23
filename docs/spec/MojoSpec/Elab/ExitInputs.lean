import VersoManual
import MojoGrimoire.Elab.ExitInputs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The destinations inside a block" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.ExitInputs MojoGrimoire.Elab.ExitInputs.weaken MojoGrimoire.Elab.ExitInputs.noArm MojoGrimoire.Elab.ExitInputs.yesArm MojoGrimoire.Elab.wayInput_mem
*Theorem.* The summaries given for the destinations agree with the slots live
there, and so they do inside each block of an `if`. In the second block they
are those of the statement. In the first one the head decides: the body of a
`try` sends an error to the handler, the body of a `finally` sends each way
through the cleanup, a case of a `match` that fails goes to the cases after it,
and every other way goes where it went.
:::

```pins
MojoGrimoire.Elab.ExitInputs 18053054609795098009

MojoGrimoire.Elab.ExitInputs.weaken 12915522365487441311

MojoGrimoire.Elab.ExitInputs.noArm 17620631728792635581

MojoGrimoire.Elab.ExitInputs.yesArm 4189686419242687279

MojoGrimoire.Elab.wayInput_mem 12290238605618770382
```
