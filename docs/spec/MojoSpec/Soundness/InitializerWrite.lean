import VersoManual
import MojoGrimoire.Soundness.InitializerWrite
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Writing a receiver field" =>

:::moduleDocs
:::

A write to `self.payload.a` replaces that part of the receiver. An earlier value there must be able to die.

:::readable MojoGrimoire.Soundness.ReceiverField MojoGrimoire.Soundness.ReceiverField.declared MojoGrimoire.Soundness.fixIndices_fields
A receiver field is a nonempty path of declared fields from `self`. Validation and execution follow the same steps. Such a path needs no index evaluation.
:::

:::readable MojoGrimoire.Soundness.emptyFieldPath MojoGrimoire.Soundness.oldField
Every part reached through fields of an empty receiver is empty. At a scalar type, even in a partially filled receiver, the old part is either empty or a complete scalar.
:::

:::readable MojoGrimoire.Soundness.writeReceiverField
Consider a field of an empty receiver or a scalar field of any receiver under construction. Suppose the expression for the new value gives a whole value of the field’s type and may change ordinary scalar parameters or allocate new cells. Assignment stores the narrowed value and destroys the old part if it held a value. The field write itself changes only the receiver cell. Its remaining blank slots are covered by the updated pending paths.
:::

```pins
MojoGrimoire.Soundness.ReceiverField 11385991819443192672

MojoGrimoire.Soundness.ReceiverField.declared 8454111123439925482

MojoGrimoire.Soundness.fixIndices_fields 2324303009797246312

MojoGrimoire.Soundness.emptyFieldPath 13829209874778738583

MojoGrimoire.Soundness.oldField 16086240762930536398

MojoGrimoire.Soundness.writeReceiverField 16048340494301043797
```
