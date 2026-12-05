import VersoManual
import MojoGrimoire.Check.ElaborationReceiverExit
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The tests of a return, binding by binding" =>

:::moduleDocs (fingerprint := "5041868433664267037")
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.ExitBinding MojoGrimoire.Check.ReceiverPreservation.exit_of_bindings MojoGrimoire.Check.ReceiverPreservation.exitBinding_elab (fingerprint := "1221484178005850547")
A return tests each binding on its own: a `mut` parameter or an initializer's receiver must be wholly initialized with no part built from its fields, and every binding but a borrowed parameter must be allowed to end. A return passes when every binding passes, and a binding's tests read only the binding and the struct declarations, which the explicit program keeps.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.ExitActive MojoGrimoire.Check.ReceiverPreservation.forIn_each MojoGrimoire.Check.ReceiverPreservation.end_of_run MojoGrimoire.Check.ReceiverPreservation.bindings_of_exit (fingerprint := "6756944674495440389")
Conversely, a return that passes where its tests apply, at the last stage of ownership, passes the tests of every binding.
:::
