import VersoManual
import MojoGrimoire.Check.ElaborationStorage
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Storage checks under the declarations of the explicit form" =>

:::moduleDocs (fingerprint := "5049736015910993026")
:::

:::readable MojoGrimoire.Check.StoragePreservation.fieldOf_eq MojoGrimoire.Check.StoragePreservation.fieldNames_eq MojoGrimoire.Check.StoragePreservation.partTy_eq MojoGrimoire.Check.StoragePreservation.remainder_eq MojoGrimoire.Check.StoragePreservation.initPart_eq (fingerprint := "7820732013664483938")
The field table gives the same type or error and the same field order under the declarations of the explicit form. Following a field path preserves its type. Splitting a previously empty parent on an assignment initializes the same parts and leaves the same siblings empty.
:::

:::readable MojoGrimoire.Check.StoragePreservation.holdsAll_go_eq MojoGrimoire.Check.StoragePreservation.holdsAll_eq MojoGrimoire.Check.StoragePreservation.partlyBuilt_eq MojoGrimoire.Check.StoragePreservation.cannotEnd_eq (fingerprint := "4042078935550560253")
Whether validation holds all of a part is preserved for every field-expansion fuel. The same partially constructed values can end, including a moved field refilled through its own fields.
:::

:::readable MojoGrimoire.Check.StoragePreservation.placeTy_eq MojoGrimoire.Check.StoragePreservation.shapeOf_eq MojoGrimoire.Check.StoragePreservation.placeTy_strip MojoGrimoire.Check.StoragePreservation.shapeOf_strip MojoGrimoire.Check.StoragePreservation.placeTy_elabPlace MojoGrimoire.Check.StoragePreservation.shapeOf_elabPlace (fingerprint := "12732648220523299087")
Making ownership explicit in the declarations preserves the type and shape of every location. Making ownership explicit in a place can add ownership operations to its subscript operands. The location still has the same type, and its shape still records the same fields and list, array or integer elements. Operand evaluation has its own check.
:::

:::readable MojoGrimoire.Check.StoragePreservation.invalidatedBy_eq MojoGrimoire.Check.StoragePreservation.recordChange_eq MojoGrimoire.Check.StoragePreservation.requireUnchanged_eq MojoGrimoire.Check.StoragePreservation.subscript_eq (fingerprint := "10288108555371192422")
Changing a location under the declarations of the explicit form invalidates exactly the same references and records the same change history. Checking an earlier location against later changes and checking an array subscript use these same shapes.
:::

:::readable MojoGrimoire.Check.StoragePreservation.readPlace_eq MojoGrimoire.Check.StoragePreservation.copyPlace_eq MojoGrimoire.Check.StoragePreservation.markMoved_eq MojoGrimoire.Check.StoragePreservation.transferPlace_eq (fingerprint := "9271451375780652921")
For a fixed place, reading its stored value, checking an implicit copy or transferring it has precisely the original validation result under the declarations of the explicit form. A move records identical uninitialized, held, moved, touched and partially constructed parts.
:::

:::readable MojoGrimoire.Check.StoragePreservation.checkPartEnd_eq MojoGrimoire.Check.StoragePreservation.checkEnd_eq MojoGrimoire.Check.StoragePreservation.checkExit_eq MojoGrimoire.Check.StoragePreservation.endScope_eq MojoGrimoire.Check.StoragePreservation.checkReplaced_eq MojoGrimoire.Check.StoragePreservation.checkDrop_eq (fingerprint := "17951239746174462410")
Explicit destruction, ending a lexical scope and returning from a function perform the same checks under the declarations of the explicit form. Equality holds for every place, variable, initial state and pass, including failures and instantiation events. A strict or conditional drop is checked directly.
:::

:::readable MojoGrimoire.Check.StoragePreservation.SameSuccess MojoGrimoire.Check.StoragePreservation.SameSuccess.refl MojoGrimoire.Check.StoragePreservation.SameSuccess.bind MojoGrimoire.Check.StoragePreservation.flowThrow_sameSuccess (fingerprint := "4557563168726694510")
Two actions agree on success when every initial state gives the same optional pair of result and final validation state. The relation composes through sequential checks. A flow diagnostic may name its source place or its annotated place. In both cases validation reports the diagnostic under the same conditions.
:::

:::readable MojoGrimoire.Check.StoragePreservation.indexed_strip MojoGrimoire.Check.StoragePreservation.splitPlace_strip MojoGrimoire.Check.StoragePreservation.splitPlace_elabPlace MojoGrimoire.Check.StoragePreservation.requireInit_sameSuccess MojoGrimoire.Check.StoragePreservation.readPlace_sameSuccess MojoGrimoire.Check.StoragePreservation.copyPlace_sameSuccess MojoGrimoire.Check.StoragePreservation.transferPlace_sameSuccess MojoGrimoire.Check.StoragePreservation.uses_elabPlace (fingerprint := "17849586224856395370")
Whenever ownership is made explicit in a place, the result has the same root, field path and intervening subscript shape. Reading, implicitly copying and transferring its storage therefore succeed with the identical value and exact final state. This covers mutable and borrowed roots, stale aliases and all source field paths. Checking an index expression itself remains part of expression checking.
:::
