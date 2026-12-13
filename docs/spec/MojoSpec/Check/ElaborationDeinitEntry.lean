import VersoManual
import MojoGrimoire.Check.ElaborationDeinitEntry
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destroying the fields of a destructor's receiver" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.Fieldwise MojoGrimoire.Check.ReceiverPreservation.dyingSelf MojoGrimoire.Check.ReceiverPreservation.fieldwise_param MojoGrimoire.Check.ReceiverPreservation.fieldwise_start
The receiver of a destructor is destroyed field by field, and so is a `deinit` parameter of a method. Once some of its direct fields are destroyed whole, only those fields are uninitialized or moved out, no part that may still hold a value lies under one of them, the whole value may hold a value only before any field is destroyed, and no part was built from its fields. On entry no field of a `deinit` parameter is destroyed yet.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.not_prefix_single MojoGrimoire.Check.ReceiverPreservation.fieldwise_end
Such a receiver may end under the destructor's rule, which treats each direct field as a value of its own: a moved direct field never makes it partly destroyed.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.fresh_single MojoGrimoire.Check.ReceiverPreservation.fieldwise_initialized MojoGrimoire.Check.ReceiverPreservation.fieldwise_mayEnd
A direct field that is not yet destroyed is initialized, and none of its parts is uninitialized, moved out or built, so it may be destroyed.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.initPart_whole MojoGrimoire.Check.ReceiverPreservation.initPart_parts MojoGrimoire.Check.ReceiverPreservation.fieldwise_moved
Destroying one more direct field keeps the receiver destroyed field by field. When the whole value was held, it is replaced by its other fields; otherwise the parts under the destroyed field are dropped.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.paramField MojoGrimoire.Check.ReceiverPreservation.selfField MojoGrimoire.Check.ReceiverPreservation.paramField_type MojoGrimoire.Check.ReceiverPreservation.drop_field
The place of a direct field of a variable destroyed field by field has the field's declared type. A strict or conditional destruction of a field that is not yet destroyed succeeds, and its resulting state is exact: only that variable's record changes.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.dropStmt MojoGrimoire.Check.ReceiverPreservation.field_drops
Any sequence of distinct direct fields of a variable destroyed field by field, none destroyed yet, may be destroyed in order, strictly or conditionally. The variable stays destroyed field by field, with exactly those fields added.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.droppedFields MojoGrimoire.Check.ReceiverPreservation.deinit_params MojoGrimoire.Check.ReceiverPreservation.outerOnly_selfFields MojoGrimoire.Check.ReceiverPreservation.drops_fields MojoGrimoire.Check.ReceiverPreservation.dropped_nodup MojoGrimoire.Check.ReceiverPreservation.dropped_typed MojoGrimoire.Check.ReceiverPreservation.deinit_entry
A destructor's explicit form first destroys the direct fields that need destruction and that are not live on entry to its body. These are distinct fields of the struct when its fields have distinct names. From the real entry state of a destructor this preamble succeeds, whatever its body keeps alive, and leaves the receiver destroyed field by field.
:::

```pins
MojoGrimoire.Check.ReceiverPreservation.Fieldwise 12848965145909254050

MojoGrimoire.Check.ReceiverPreservation.dyingSelf 16454382390763193228

MojoGrimoire.Check.ReceiverPreservation.fieldwise_start 10076728969926940435

MojoGrimoire.Check.ReceiverPreservation.not_prefix_single 14820782890829457179

MojoGrimoire.Check.ReceiverPreservation.fieldwise_end 10158937784760235801

MojoGrimoire.Check.ReceiverPreservation.fresh_single 13127987568953480472

MojoGrimoire.Check.ReceiverPreservation.fieldwise_initialized 16362649447651031968

MojoGrimoire.Check.ReceiverPreservation.fieldwise_mayEnd 14345187203011015814

MojoGrimoire.Check.ReceiverPreservation.initPart_whole 17250031463018782659

MojoGrimoire.Check.ReceiverPreservation.initPart_parts 14405632247740112802

MojoGrimoire.Check.ReceiverPreservation.fieldwise_moved 5659759641286540524

MojoGrimoire.Check.ReceiverPreservation.selfField 8893400524322383837

MojoGrimoire.Check.ReceiverPreservation.drop_field 7446820830554002034

MojoGrimoire.Check.ReceiverPreservation.dropStmt 7673811436610949561

MojoGrimoire.Check.ReceiverPreservation.field_drops 10147114226412204996

MojoGrimoire.Check.ReceiverPreservation.droppedFields 816076978985273569

MojoGrimoire.Check.ReceiverPreservation.deinit_params 9737214170636491527

MojoGrimoire.Check.ReceiverPreservation.drops_fields 17846340319474260576

MojoGrimoire.Check.ReceiverPreservation.dropped_nodup 7009542142101821522

MojoGrimoire.Check.ReceiverPreservation.dropped_typed 5304473587592238273

MojoGrimoire.Check.ReceiverPreservation.deinit_entry 13710218542606932075

MojoGrimoire.Check.ReceiverPreservation.outerOnly_selfFields 15708192045252870655

MojoGrimoire.Check.ReceiverPreservation.fieldwise_param 16371457013180716476

MojoGrimoire.Check.ReceiverPreservation.paramField 27969671303827938

MojoGrimoire.Check.ReceiverPreservation.paramField_type 12514391581964398445
```
