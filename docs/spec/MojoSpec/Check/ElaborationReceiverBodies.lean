import VersoManual
import MojoGrimoire.Check.ElaborationReceiverBodies
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Initializers and destructors in the explicit program" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.ReceiverBlocks MojoGrimoire.Check.ReceiverPreservation.exit_inactive MojoGrimoire.Check.ReceiverPreservation.bodyRun MojoGrimoire.Check.ReceiverPreservation.checkBody_run MojoGrimoire.Check.ReceiverPreservation.initial_params
The rest of a receiver's body is its block. A simulation of the block relates an accepted source block, whose return passes where its end is reachable, to an accepted explicit block that reaches its end exactly when the source block does, where the tests of a return apply exactly when they apply in the source, whose bindings other than the receiver pass those tests whenever all of the source's bindings do, and whose receiver, where those tests apply, is related to the source's.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.receiver_body
Given such a simulation and a relation that carries the receiver's tests over, an accepted receiver body that, like its explicit body, holds no `break` or `continue` outside a loop gives the same result in the explicit program: it has neither a value nor a reference result, so no return is missing, and where its end is reachable its return passes.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.checkOrigin_elab MojoGrimoire.Check.ReceiverPreservation.checkSignature_deinit MojoGrimoire.Check.ReceiverPreservation.KeepsUnowned MojoGrimoire.Check.ReceiverPreservation.initOwned MojoGrimoire.Check.ReceiverPreservation.init_receiver MojoGrimoire.Check.ReceiverPreservation.init_shape_result MojoGrimoire.Check.ReceiverPreservation.init_types MojoGrimoire.Check.ReceiverPreservation.init_flow
An initializer keeps its signature, origin and shape and returns nothing, with no origin. When every parameter of the receiver's name is an `out` parameter and the body declares no slot of that name, the receiver roots no owned slot, so a simulation that keeps the record of every binding rooting no owned slot keeps the receiver's record. Its type and ownership results then carry over given the simulation of its block.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.FieldwiseEnd MojoGrimoire.Check.ReceiverPreservation.deinit_receiver MojoGrimoire.Check.ReceiverPreservation.deinit_types MojoGrimoire.Check.ReceiverPreservation.deinit_flow
A destructor keeps its signature, so its results carry over given a simulation of its block and a relation between the two receivers that carries the destructor's tests of a return over. One such relation is that the explicit receiver ends destroyed field by field, which passes those tests whatever the source's receiver was; it does not hold when the destructor moves its receiver out whole.
:::

```pins
MojoGrimoire.Check.ReceiverPreservation.ReceiverBlocks 5219340073313375485

MojoGrimoire.Check.ReceiverPreservation.exit_inactive 17912146648253730938

MojoGrimoire.Check.ReceiverPreservation.bodyRun 16187615982573587320

MojoGrimoire.Check.ReceiverPreservation.checkBody_run 9329701234432011625

MojoGrimoire.Check.ReceiverPreservation.initial_params 3760455499356313135

MojoGrimoire.Check.ReceiverPreservation.receiver_body 1337832609835260400

MojoGrimoire.Check.ReceiverPreservation.checkOrigin_elab 8160264330482742161

MojoGrimoire.Check.ReceiverPreservation.checkSignature_deinit 12395210120569861557

MojoGrimoire.Check.ReceiverPreservation.KeepsUnowned 781361870162288872

MojoGrimoire.Check.ReceiverPreservation.initOwned 2126780766542689223

MojoGrimoire.Check.ReceiverPreservation.init_receiver 12426284933701812204

MojoGrimoire.Check.ReceiverPreservation.init_shape_result 17466567711271540327

MojoGrimoire.Check.ReceiverPreservation.init_types 7782548855748986695

MojoGrimoire.Check.ReceiverPreservation.init_flow 9000233006773751690

MojoGrimoire.Check.ReceiverPreservation.FieldwiseEnd 17865986660478099493

MojoGrimoire.Check.ReceiverPreservation.deinit_receiver 643291500908197190

MojoGrimoire.Check.ReceiverPreservation.deinit_types 5702121318679403702

MojoGrimoire.Check.ReceiverPreservation.deinit_flow 4979856434680356470
```
