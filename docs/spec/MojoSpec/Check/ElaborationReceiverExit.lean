import VersoManual
import MojoGrimoire.Check.ElaborationReceiverExit
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The tests of a return, binding by binding" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.ExitBinding MojoGrimoire.Check.ReceiverPreservation.exit_of_bindings MojoGrimoire.Check.ReceiverPreservation.exitBinding_elab
A return tests each binding on its own: a `mut` parameter or an initializer's receiver must be wholly initialized with no part built from its fields, and every binding but a borrowed parameter must be allowed to end. A return passes when every binding passes, and a binding's tests read only the binding and the struct declarations, which the explicit program keeps.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.ExitActive MojoGrimoire.Check.ReceiverPreservation.forIn_each MojoGrimoire.Check.ReceiverPreservation.end_of_run MojoGrimoire.Check.ReceiverPreservation.bindings_of_exit
Conversely, a return that passes where its tests apply, at the last stage of ownership, passes the tests of every binding.
:::

```pins
MojoGrimoire.Check.ReceiverPreservation.ExitBinding 13400580296964220577

MojoGrimoire.Check.ReceiverPreservation.exit_of_bindings 12470464400271877644

MojoGrimoire.Check.ReceiverPreservation.exitBinding_elab 5224657987428362954

MojoGrimoire.Check.ReceiverPreservation.ExitActive 17093343071082012294

MojoGrimoire.Check.ReceiverPreservation.forIn_each 2715121818512522207

MojoGrimoire.Check.ReceiverPreservation.end_of_run 12631644585652503870

MojoGrimoire.Check.ReceiverPreservation.bindings_of_exit 12343383859809873573
```
