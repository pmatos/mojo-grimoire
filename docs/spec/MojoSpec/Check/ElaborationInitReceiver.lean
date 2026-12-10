import VersoManual
import MojoGrimoire.Check.ElaborationInitReceiver
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The receiver of an initializer is never destroyed" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.mem_union MojoGrimoire.Check.ReceiverPreservation.mem_union_left MojoGrimoire.Check.ReceiverPreservation.place_mem_union_right MojoGrimoire.Check.ReceiverPreservation.mem_declaredBlock_append
A slot of a union is in one of its two lists, and a slot that a sequence of statements declares is declared by its first or its second part.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.declared_tempDecls MojoGrimoire.Check.ReceiverPreservation.declared_tempStmt MojoGrimoire.Check.ReceiverPreservation.declared_tempBlock
Naming the temporaries of a block declares only the slots that the block declares and the hidden cells of its temporaries.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.self_not_temp MojoGrimoire.Check.ReceiverPreservation.init_unrooted
No slot that an initializer owns has its receiver as its root: every parameter of the receiver's name is an `out` parameter, a hidden cell has another name, and the body declares no slot of that name. So destroying the slots it owns never touches the receiver.
:::

```pins
MojoGrimoire.Check.ReceiverPreservation.mem_union 17553573458915619886

MojoGrimoire.Check.ReceiverPreservation.mem_union_left 5543740322648186195

MojoGrimoire.Check.ReceiverPreservation.place_mem_union_right 1039600097325242306

MojoGrimoire.Check.ReceiverPreservation.mem_declaredBlock_append 11624270954972095748

MojoGrimoire.Check.ReceiverPreservation.declared_tempDecls 13058548468167276737

MojoGrimoire.Check.ReceiverPreservation.declared_tempStmt 4310037019537503035

MojoGrimoire.Check.ReceiverPreservation.declared_tempBlock 14895979569429032720

MojoGrimoire.Check.ReceiverPreservation.self_not_temp 6294059012259657604

MojoGrimoire.Check.ReceiverPreservation.init_unrooted 12398470765007387034
```
