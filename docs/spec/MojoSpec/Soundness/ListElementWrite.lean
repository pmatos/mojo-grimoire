import VersoManual
import MojoGrimoire.Soundness.ListElementWrite
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The order of an element assignment" =>

:::moduleDocs (fingerprint := "8611781673841910134")
:::

An assignment evaluates its numeric index and checks its bounds before evaluating its value. Writing then uses that fixed index, even if the value changes a variable that the index read.

:::readable MojoGrimoire.Soundness.elemRefAt MojoGrimoire.Soundness.assignElemAt (fingerprint := "12385984351134677212")
The initialized receiver determines the location. The index, which may be a literal, is evaluated and checked against its list before the value, which carries no destruction of its own, is evaluated. The value can affect scalar locals without changing the list or the index already chosen.
:::

:::readable MojoGrimoire.Soundness.RunsStmt.assignElem (fingerprint := "15354323707457136597")
Replacing the old scalar element, with a literal `Int` stored as an `Int`, retains the local frame. Only the list root and the cells that its operands change can be rewritten.
:::
