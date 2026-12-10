import VersoManual
import MojoGrimoire.Soundness.ListElementWriteCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a scalar list element assignment" =>

:::moduleDocs (fingerprint := "2911633026256477481")
:::

An element assignment uses a named list of scalars. The index gives an `Int` and the value has its element type.

:::readable MojoGrimoire.Soundness.listElementTypeReads MojoGrimoire.Soundness.changeListElementReads MojoGrimoire.Soundness.listElementTypeCheckReads MojoGrimoire.Soundness.skipListIndexRecheck (fingerprint := "767014195077189986")
The destination has the element type of its list. Recording the change of a list variable that is no reference, when every reference bound with `ref` points into a whole variable, preserves the local bindings. The late recheck for integer subscripts does not apply.
:::

:::readable MojoGrimoire.Soundness.finishListElementReads MojoGrimoire.Soundness.checkedListElementAssignPresent MojoGrimoire.Soundness.checkedListElementAssign (fingerprint := "4436993658534690484")
An accepted assignment leaves the scope unchanged and, in live ownership validation, supplies the initialized list and both typed operands required to write one element safely.
:::
