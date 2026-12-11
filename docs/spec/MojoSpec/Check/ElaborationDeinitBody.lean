import VersoManual
import MojoGrimoire.Check.ElaborationDeinitBody
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destructors consisting of pass statements" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.fieldwise_exit MojoGrimoire.Check.ReceiverPreservation.exit_verdict
A body whose only binding is a receiver destroyed field by field may return. A body that holds no `break` or `continue` outside a loop, reaches its end, records no instantiation and may return has the verdict of its signature, origin and result alone.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.elabDeinit_passes MojoGrimoire.Check.ReceiverPreservation.deinit_start MojoGrimoire.Check.ReceiverPreservation.source_normal MojoGrimoire.Check.ReceiverPreservation.lowered_normal
The explicit form of a destructor of `pass` statements destroys every field that needs destruction, then runs the same statements. Both the source and the explicit body reach their end and may return.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.deinit_pass_eq
Such a destructor has the same type and ownership verdict in the explicit program, folded or not, when its struct's name finds it and its fields have distinct names.
:::

```pins
MojoGrimoire.Check.ReceiverPreservation.fieldwise_exit 15297156874998117046

MojoGrimoire.Check.ReceiverPreservation.exit_verdict 18230380330127171227

MojoGrimoire.Check.ReceiverPreservation.elabDeinit_passes 10852269857971312378

MojoGrimoire.Check.ReceiverPreservation.deinit_start 13785521875117996985

MojoGrimoire.Check.ReceiverPreservation.source_normal 5860584325290114007

MojoGrimoire.Check.ReceiverPreservation.lowered_normal 9914328678975438275

MojoGrimoire.Check.ReceiverPreservation.deinit_pass_eq 471536921950477218
```
