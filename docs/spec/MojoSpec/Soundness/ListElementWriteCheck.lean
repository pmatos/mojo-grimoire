import VersoManual
import MojoGrimoire.Soundness.ListElementWriteCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a scalar list element assignment" =>

:::moduleDocs (fingerprint := "18326887178631566407")
:::

An element assignment uses a named list of scalars. The index gives an `Int` and the value has its element type.

:::readable MojoGrimoire.Soundness.listElementTypeReads MojoGrimoire.Soundness.changeListElementReads MojoGrimoire.Soundness.listElementTypeCheckReads MojoGrimoire.Soundness.skipListIndexRecheck (fingerprint := "11491073006184497033")
The destination has the element type of its list. Recording the change preserves the local bindings. The late recheck for integer subscripts does not apply.
:::

:::readable MojoGrimoire.Soundness.finishListElementReads MojoGrimoire.Soundness.checkedListElementAssignPresent MojoGrimoire.Soundness.checkedListElementAssign (fingerprint := "17283346945009135365")
An accepted assignment leaves the scope unchanged and, in live ownership validation, supplies the initialized list and both typed operands required to write one element safely.
:::
