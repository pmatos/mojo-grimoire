import VersoManual
import MojoGrimoire.Check.ElaborationInitReceiver
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The receiver of an initializer is never destroyed" =>

:::moduleDocs (fingerprint := "5469571193390221427")
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.mem_union MojoGrimoire.Check.ReceiverPreservation.mem_union_left MojoGrimoire.Check.ReceiverPreservation.place_mem_union_right MojoGrimoire.Check.ReceiverPreservation.mem_declaredBlock_append (fingerprint := "12138897747622972020")
A slot of a union is in one of its two lists, and a slot that a sequence of statements declares is declared by its first or its second part.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.declared_tempDecls MojoGrimoire.Check.ReceiverPreservation.declared_tempStmt MojoGrimoire.Check.ReceiverPreservation.declared_tempBlock (fingerprint := "11020027614649665266")
Naming the temporaries of a block declares only the slots that the block declares and the hidden cells of its temporaries.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.self_not_temp MojoGrimoire.Check.ReceiverPreservation.init_unrooted (fingerprint := "2155856705544087685")
No slot that an initializer owns has its receiver as its root: every parameter of the receiver's name is an `out` parameter, a hidden cell has another name, and the body declares no slot of that name. So destroying the slots it owns never touches the receiver.
:::
