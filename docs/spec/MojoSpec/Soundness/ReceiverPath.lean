import VersoManual
import MojoGrimoire.Soundness.ReceiverPath
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The receiver of an initializer and its uninitialized parts" =>

:::moduleDocs (fingerprint := "298894272641267415")
:::

While an initializer builds its receiver, the parts it has not assigned yet are listed as uninitialized. Every blank slot of the receiver lies at or below one of them. An assignment at any path of fields keeps this, an assigned field holds a whole value, and once no part is uninitialized the receiver is whole. These facts hold of writes of whole values; a statement that leaves a blank in the receiver, such as moving a field out, is not one of them.

:::readable MojoGrimoire.Soundness.FieldPath.declaredNames MojoGrimoire.Soundness.get_field_append MojoGrimoire.Soundness.FieldPath.append (fingerprint := "1375995399005962778")
A path of fields of a type is declared at it. Reading at a path of fields reads at its first part, then at the rest, and one path of fields after another is a path of fields.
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
A receiver ready for no uninitialized part has no blank slot at any path of fields. When the fields of each struct have distinct names, as in an accepted program, a value under construction with no such blank is whole. So the receiver is whole where the body returns: a return that passes its tests at the last stage of ownership, where they apply, leaves the receiver no uninitialized part.
:::

:::readable MojoGrimoire.Soundness.InitializerFields.lookupTyped MojoGrimoire.Soundness.InitializerValue.getField MojoGrimoire.Soundness.ReceiverPathReady.read (fingerprint := "209869218716587716")
A path of fields of a value under construction reaches a value under construction of the path's type. When the part at that path is initialized, nothing at it or below it is uninitialized, so the value there is whole even while another field is blank.
:::
