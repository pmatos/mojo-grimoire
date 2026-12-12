import VersoManual
import MojoGrimoire.Soundness.ListElementWriteCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a scalar list element assignment" =>

:::moduleDocs
:::

An element assignment uses a named list of scalars. The index gives an `Int` and the value has its element type.

:::readable MojoGrimoire.Soundness.listElementTypeReads MojoGrimoire.Soundness.changeListElementReads MojoGrimoire.Soundness.listElementTypeCheckReads MojoGrimoire.Soundness.skipListIndexRecheck
The destination has the element type of its list. Recording the change of a list variable that is no reference, when every reference bound with `ref` points into a whole variable, preserves the local bindings. The late recheck for integer subscripts does not apply.
:::

:::readable MojoGrimoire.Soundness.finishListElementReads MojoGrimoire.Soundness.checkedListElementAssignPresent MojoGrimoire.Soundness.checkedListElementAssign
An accepted assignment leaves the scope unchanged and, in live ownership validation, supplies the initialized, writable list and both typed operands required to write one element safely.
:::

```pins
MojoGrimoire.Soundness.listElementTypeReads 8251702175181955668

MojoGrimoire.Soundness.changeListElementReads 12130301917146679687

MojoGrimoire.Soundness.listElementTypeCheckReads 17647800650969531522

MojoGrimoire.Soundness.skipListIndexRecheck 11532246661914895076

MojoGrimoire.Soundness.finishListElementReads 5702536939150940690

MojoGrimoire.Soundness.checkedListElementAssignPresent 1936639777448460199

MojoGrimoire.Soundness.checkedListElementAssign 5239504082993061723
```
