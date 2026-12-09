import VersoManual
import MojoGrimoire.Soundness.ReceiverPath
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The receiver of an initializer and its uninitialized parts" =>

:::moduleDocs (fingerprint := "7417028063116640575")
:::

While an initializer builds its receiver, the parts it has not assigned yet are listed as uninitialized. Every blank slot of the receiver lies at or below one of them. An assignment at any path of fields keeps this, an assigned field holds a whole value, and once no part is uninitialized the receiver is whole. A `return` of a value assigns the whole receiver, the empty path, so it is one such assignment.

:::readable MojoGrimoire.Soundness.FieldPath.declaredNames MojoGrimoire.Soundness.get_field_append MojoGrimoire.Soundness.field_steps_prefix MojoGrimoire.Soundness.FieldPath.append (fingerprint := "18394982740471176446")
A path of fields of a type is declared at it. Reading at a path of fields reads at its first part, then at the rest, and one path of fields after another is a path of fields. A prefix of the steps of two paths of fields is a prefix of their names.
:::

:::readable MojoGrimoire.Soundness.initializedField_of_lookup MojoGrimoire.Soundness.initializedPath_not_blank MojoGrimoire.Soundness.blank_after_set_apart (fingerprint := "17880486964239310472")
A value that holds a value all the way down has no blank part. So a blank part left after a whole value is written lies apart from the written path: neither is a prefix of the other.
:::

:::readable MojoGrimoire.Soundness.ReceiverPathReady MojoGrimoire.Soundness.ReceiverPathReady.blank (fingerprint := "5623922763149201667")
*Definition: a receiver ready for its uninitialized parts.* A receiver is ready for a list of uninitialized parts when it is a value under construction of its type and each blank slot at a path of fields lies at or below one of the parts. The blank receiver is ready for the whole receiver uninitialized.
:::

:::readable MojoGrimoire.Soundness.ReceiverPathReady.set MojoGrimoire.Soundness.ReceiverPathReady.write (fingerprint := "4743233485509564503")
Writing a whole value at a declared path keeps the receiver ready for the uninitialized parts that the assignment leaves. The write takes a step, puts the value at that place and spares every part apart from it.
:::

:::readable MojoGrimoire.Soundness.ReceiverPathReady.noBlank MojoGrimoire.Soundness.NoBlankBelow MojoGrimoire.Soundness.InitializerValue.whole_of_noBlank MojoGrimoire.Soundness.InitializerFields.whole_of_noBlank MojoGrimoire.Soundness.ReceiverPathReady.whole MojoGrimoire.Soundness.ReceiverPathReady.whole_of_exit (fingerprint := "8686719399661346338")
A receiver ready for no uninitialized part has no blank slot at any path of fields, and a value under construction with no such blank is whole. So the receiver is whole where the body returns: a return passes only when the receiver has no uninitialized part.
:::

:::readable MojoGrimoire.Soundness.InitializerFields.lookupTyped MojoGrimoire.Soundness.InitializerValue.getField MojoGrimoire.Soundness.ReceiverPathReady.read (fingerprint := "209869218716587716")
A path of fields of a value under construction reaches a value under construction of the path's type. When the part at that path is initialized, nothing at it or below it is uninitialized, so the value there is whole even while another field is blank.
:::
