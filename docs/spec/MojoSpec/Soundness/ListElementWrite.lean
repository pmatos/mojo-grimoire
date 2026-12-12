import VersoManual
import MojoGrimoire.Soundness.ListElementWrite
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The order of an element assignment" =>

:::moduleDocs
:::

An assignment evaluates its numeric index and checks its bounds before evaluating its value. Writing then uses that fixed index, even if the value changes a variable that the index read.

:::readable MojoGrimoire.Soundness.elemRefAt MojoGrimoire.Soundness.assignElemAt
The writable, initialized receiver determines the location. The index, which may be a literal, is evaluated and checked against its list before the value, which carries no destruction of its own, is evaluated. The value can affect scalar locals without changing the list or the index already chosen.
:::

:::readable MojoGrimoire.Soundness.RunsStmt.assignElem
Replacing the old scalar element of a list variable that is no reference, with a literal `Int` stored as an `Int`, retains the local frame. Only the list root and the cells that its operands change can be rewritten.
:::

```pins
MojoGrimoire.Soundness.elemRefAt 14214098700796154763

MojoGrimoire.Soundness.assignElemAt 8644768631265930080

MojoGrimoire.Soundness.RunsStmt.assignElem 15034178485652214400
```
