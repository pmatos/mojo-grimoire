import VersoManual
import MojoGrimoire.Check.ElaborationStorage
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Storage checks under the declarations of the explicit form" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.StoragePreservation.fieldOf_eq MojoGrimoire.Check.StoragePreservation.fieldNames_eq MojoGrimoire.Check.StoragePreservation.partTy_eq MojoGrimoire.Check.StoragePreservation.remainder_eq MojoGrimoire.Check.StoragePreservation.initPart_eq
The field table gives the same type or error and the same field order under the declarations of the explicit form. Following a field path preserves its type. Splitting a previously empty parent on an assignment initializes the same parts and leaves the same siblings empty.
:::

:::readable MojoGrimoire.Check.StoragePreservation.holdsAll_go_eq MojoGrimoire.Check.StoragePreservation.holdsAll_eq MojoGrimoire.Check.StoragePreservation.partlyBuilt_eq MojoGrimoire.Check.StoragePreservation.cannotEnd_eq
Whether validation holds all of a part is preserved for every field-expansion fuel. The same partially constructed values can end, including a moved field refilled through its own fields.
:::

:::readable MojoGrimoire.Check.StoragePreservation.placeTy_eq MojoGrimoire.Check.StoragePreservation.shapeOf_eq MojoGrimoire.Check.StoragePreservation.placeTy_strip MojoGrimoire.Check.StoragePreservation.shapeOf_strip MojoGrimoire.Check.StoragePreservation.placeTy_elabPlace MojoGrimoire.Check.StoragePreservation.shapeOf_elabPlace
Making ownership explicit in the declarations preserves the type and shape of every location. Making ownership explicit in a place can add ownership operations to its subscript operands. The location still has the same type, and its shape still records the same fields and list, array or integer elements. Operand evaluation has its own check.
:::

:::readable MojoGrimoire.Check.StoragePreservation.invalidatedBy_eq MojoGrimoire.Check.StoragePreservation.recordChange_eq MojoGrimoire.Check.StoragePreservation.requireUnchanged_eq MojoGrimoire.Check.StoragePreservation.subscript_eq
Changing a location under the declarations of the explicit form invalidates exactly the same references and records the same change history. Checking an earlier location against later changes and checking an array subscript use these same shapes.
:::

:::readable MojoGrimoire.Check.StoragePreservation.readPlace_eq MojoGrimoire.Check.StoragePreservation.copyPlace_eq MojoGrimoire.Check.StoragePreservation.markMoved_eq MojoGrimoire.Check.StoragePreservation.transferPlace_eq
For a fixed place, reading its stored value, checking an implicit copy or transferring it has precisely the original validation result under the declarations of the explicit form. A move records identical uninitialized, held, moved, touched and partially constructed parts.
:::

:::readable MojoGrimoire.Check.StoragePreservation.checkPartEnd_eq MojoGrimoire.Check.StoragePreservation.checkEnd_eq MojoGrimoire.Check.StoragePreservation.checkExit_eq MojoGrimoire.Check.StoragePreservation.endScope_eq MojoGrimoire.Check.StoragePreservation.checkReplaced_eq MojoGrimoire.Check.StoragePreservation.checkDrop_eq
Explicit destruction, ending a lexical scope and returning from a function perform the same checks under the declarations of the explicit form. Equality holds for every place, variable, initial state and pass, including failures and instantiation events. A strict or conditional drop is checked directly.
:::

:::readable MojoGrimoire.Check.StoragePreservation.SameSuccess MojoGrimoire.Check.StoragePreservation.SameSuccess.refl MojoGrimoire.Check.StoragePreservation.SameSuccess.bind MojoGrimoire.Check.StoragePreservation.flowThrow_sameSuccess
Two actions agree on success when every initial state gives the same optional pair of result and final validation state. The relation composes through sequential checks. A flow diagnostic may name its source place or its annotated place. In both cases validation reports the diagnostic under the same conditions.
:::

:::readable MojoGrimoire.Check.StoragePreservation.indexed_strip MojoGrimoire.Check.StoragePreservation.splitPlace_strip MojoGrimoire.Check.StoragePreservation.splitPlace_elabPlace MojoGrimoire.Check.StoragePreservation.requireInit_sameSuccess MojoGrimoire.Check.StoragePreservation.indexed_rebase MojoGrimoire.Check.StoragePreservation.splitPlace_rebase MojoGrimoire.Check.StoragePreservation.forIn_requireInit_sameSuccess MojoGrimoire.Check.StoragePreservation.readPlace_sameSuccess MojoGrimoire.Check.StoragePreservation.copyPlace_sameSuccess MojoGrimoire.Check.StoragePreservation.transferPlace_sameSuccess MojoGrimoire.Check.StoragePreservation.uses_elabPlace
Whenever ownership is made explicit in a place, the result has the same root, field path and intervening subscript shape. Reading, implicitly copying and transferring its storage therefore succeed with the identical value and exact final state. The same place in an origin of a reference is the origin followed by the fields of the place up to its first subscript, so two places with the same root and field path read the same part of every origin. This covers mutable and borrowed roots, stale aliases and all source field paths. Checking an index expression itself remains part of expression checking.
:::

:::readable MojoGrimoire.Check.StoragePreservation.rejectLackedMember_strip
Removing what a place's subscripts do keeps the verdict of a member used on a struct's name.
:::

```pins
MojoGrimoire.Check.StoragePreservation.fieldOf_eq 2448260399992589766

MojoGrimoire.Check.StoragePreservation.fieldNames_eq 18261303517819158614

MojoGrimoire.Check.StoragePreservation.partTy_eq 3117993483629644588

MojoGrimoire.Check.StoragePreservation.remainder_eq 16573124321077639793

MojoGrimoire.Check.StoragePreservation.initPart_eq 2961286460087205067

MojoGrimoire.Check.StoragePreservation.holdsAll_go_eq 11660486288683713687

MojoGrimoire.Check.StoragePreservation.holdsAll_eq 10158568677486946051

MojoGrimoire.Check.StoragePreservation.partlyBuilt_eq 9664435418256653271

MojoGrimoire.Check.StoragePreservation.cannotEnd_eq 6745079114364316569

MojoGrimoire.Check.StoragePreservation.placeTy_eq 11128834087543588173

MojoGrimoire.Check.StoragePreservation.shapeOf_eq 5451471338617792137

MojoGrimoire.Check.StoragePreservation.placeTy_strip 12643725794595389216

MojoGrimoire.Check.StoragePreservation.shapeOf_strip 9798819793136640294

MojoGrimoire.Check.StoragePreservation.placeTy_elabPlace 5971651566681826530

MojoGrimoire.Check.StoragePreservation.shapeOf_elabPlace 16354760325770260464

MojoGrimoire.Check.StoragePreservation.invalidatedBy_eq 14473598281456948579

MojoGrimoire.Check.StoragePreservation.recordChange_eq 4936915934693699566

MojoGrimoire.Check.StoragePreservation.requireUnchanged_eq 3120939522539155564

MojoGrimoire.Check.StoragePreservation.subscript_eq 8573894504644229260

MojoGrimoire.Check.StoragePreservation.readPlace_eq 7414143208671621372

MojoGrimoire.Check.StoragePreservation.copyPlace_eq 152602622001582581

MojoGrimoire.Check.StoragePreservation.markMoved_eq 3407584837396891482

MojoGrimoire.Check.StoragePreservation.transferPlace_eq 17302879033430360389

MojoGrimoire.Check.StoragePreservation.checkPartEnd_eq 4480012165752484645

MojoGrimoire.Check.StoragePreservation.checkEnd_eq 15706818466706120035

MojoGrimoire.Check.StoragePreservation.checkExit_eq 6160053235554878033

MojoGrimoire.Check.StoragePreservation.endScope_eq 15890698683524261731

MojoGrimoire.Check.StoragePreservation.checkReplaced_eq 10309059576375913706

MojoGrimoire.Check.StoragePreservation.checkDrop_eq 6721944074371389055

MojoGrimoire.Check.StoragePreservation.SameSuccess 1448107209639795373

MojoGrimoire.Check.StoragePreservation.SameSuccess.refl 13217813852824436348

MojoGrimoire.Check.StoragePreservation.SameSuccess.bind 10213375443985098025

MojoGrimoire.Check.StoragePreservation.flowThrow_sameSuccess 12678687231427159041

MojoGrimoire.Check.StoragePreservation.indexed_strip 8029304287159513453

MojoGrimoire.Check.StoragePreservation.splitPlace_strip 14623222767937297177

MojoGrimoire.Check.StoragePreservation.splitPlace_elabPlace 8072226948361690084

MojoGrimoire.Check.StoragePreservation.requireInit_sameSuccess 8517906182724583420

MojoGrimoire.Check.StoragePreservation.readPlace_sameSuccess 6721860930526944175

MojoGrimoire.Check.StoragePreservation.copyPlace_sameSuccess 16090208205381007594

MojoGrimoire.Check.StoragePreservation.transferPlace_sameSuccess 14938129095409394658

MojoGrimoire.Check.StoragePreservation.uses_elabPlace 12501226963370989326

MojoGrimoire.Check.StoragePreservation.indexed_rebase 17891921606344177638

MojoGrimoire.Check.StoragePreservation.splitPlace_rebase 9512058147680388161

MojoGrimoire.Check.StoragePreservation.forIn_requireInit_sameSuccess 5966953257331439533

MojoGrimoire.Check.StoragePreservation.rejectLackedMember_strip 428706958520836115
```
