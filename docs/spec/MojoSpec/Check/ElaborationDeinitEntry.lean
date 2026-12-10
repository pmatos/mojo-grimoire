import VersoManual
import MojoGrimoire.Check.ElaborationDeinitEntry
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destroying the fields of a destructor's receiver" =>

:::moduleDocs (fingerprint := "10963064983347486581")
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.Fieldwise MojoGrimoire.Check.ReceiverPreservation.dyingSelf MojoGrimoire.Check.ReceiverPreservation.fieldwise_start (fingerprint := "8732866860995964145")
The receiver of a destructor is destroyed field by field. Once some of its direct fields are destroyed whole, only those fields are uninitialized or moved out, no part that may still hold a value lies under one of them, the whole value may hold a value only before any field is destroyed, and no part was built from its fields. On entry no field is destroyed yet.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.not_prefix_single MojoGrimoire.Check.ReceiverPreservation.fieldwise_end (fingerprint := "8399845819775761181")
Such a receiver may end under the destructor's rule, which treats each direct field as a value of its own: a moved direct field never makes it partly destroyed.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.fresh_single MojoGrimoire.Check.ReceiverPreservation.fieldwise_initialized MojoGrimoire.Check.ReceiverPreservation.fieldwise_mayEnd (fingerprint := "529824393917578090")
A direct field that is not yet destroyed is initialized, and none of its parts is uninitialized, moved out or built, so it may be destroyed.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.initPart_whole MojoGrimoire.Check.ReceiverPreservation.initPart_parts MojoGrimoire.Check.ReceiverPreservation.fieldwise_moved (fingerprint := "15239576241333092369")
Destroying one more direct field keeps the receiver destroyed field by field. When the whole value was held, it is replaced by its other fields; otherwise the parts under the destroyed field are dropped.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.selfField MojoGrimoire.Check.ReceiverPreservation.selfField_type MojoGrimoire.Check.ReceiverPreservation.drop_field (fingerprint := "12323374509696087571")
The place of a direct field of the receiver has the field's declared type. A strict or conditional destruction of a field that is not yet destroyed succeeds, and its resulting state is exact: only the receiver's record changes.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.dropStmt MojoGrimoire.Check.ReceiverPreservation.field_drops (fingerprint := "12164154288971384091")
Any sequence of distinct direct fields, none destroyed yet, may be destroyed in order, strictly or conditionally. The receiver stays destroyed field by field, with exactly those fields added.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.droppedFields MojoGrimoire.Check.ReceiverPreservation.deinit_params MojoGrimoire.Check.ReceiverPreservation.outerOnly_selfFields MojoGrimoire.Check.ReceiverPreservation.drops_fields MojoGrimoire.Check.ReceiverPreservation.dropped_nodup MojoGrimoire.Check.ReceiverPreservation.dropped_typed MojoGrimoire.Check.ReceiverPreservation.deinit_entry (fingerprint := "12176806696489855750")
A destructor's explicit form first destroys the direct fields that need destruction and that are not live on entry to its body. These are distinct fields of the struct when its fields have distinct names. From the real entry state of a destructor this preamble succeeds, whatever its body keeps alive, and leaves the receiver destroyed field by field.
:::
