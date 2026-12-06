import VersoManual
import MojoGrimoire.Check.ElaborationDeinitBody
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destructors consisting of pass statements" =>

:::moduleDocs (fingerprint := "1604865687544537915")
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.fieldwise_exit MojoGrimoire.Check.ReceiverPreservation.exit_verdict (fingerprint := "10255931718697115259")
A body whose only binding is a receiver destroyed field by field may return. A body that reaches its end, records no instantiation and may return has the verdict of its signature, origin and result alone.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.elabDeinit_passes MojoGrimoire.Check.ReceiverPreservation.deinit_start MojoGrimoire.Check.ReceiverPreservation.source_normal MojoGrimoire.Check.ReceiverPreservation.lowered_normal (fingerprint := "10002141571973566421")
The explicit form of a destructor of `pass` statements destroys every field that needs destruction, then runs the same statements. Both the source and the explicit body reach their end and may return.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.deinit_pass_eq (fingerprint := "2330611233877976397")
Such a destructor has the same type and ownership verdict in the explicit program, folded or not, when its struct's name finds it and its fields have distinct names.
:::
