import VersoManual
import MojoGrimoire.Check.ElaborationReceiverBodies
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Initializers and destructors in the explicit program" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.ReceiverBlocks MojoGrimoire.Check.ReceiverPreservation.exit_inactive MojoGrimoire.Check.ReceiverPreservation.bodyRun MojoGrimoire.Check.ReceiverPreservation.checkBody_run MojoGrimoire.Check.ReceiverPreservation.fieldless_elab MojoGrimoire.Check.ReceiverPreservation.initial_params
Making ownership explicit preserves which structs have no fields. The same parameters and declaration name therefore give the same receiver on entry.

The rest of a receiver's body is its block. A simulation of the block relates an accepted source block, whose return passes where its end is reachable, to an accepted explicit block that reaches its end exactly when the source block does, where the tests of a return apply exactly when they apply in the source, whose bindings other than the receiver pass those tests whenever all of the source's bindings do, and whose receiver, where those tests apply, is related to the source's.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.receiver_body
Suppose both programs agree on which types have no fields and the receiver relation carries its exit tests over. Given the block simulation, an accepted receiver body gives the same result in its explicit form when neither body has a `break` or `continue` outside a loop. The body returns neither a value nor a reference, so no return is missing. Where the end is reachable, the return passes.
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

MojoGrimoire.Check.ReceiverPreservation.bodyRun 3672414553258697908

MojoGrimoire.Check.ReceiverPreservation.checkBody_run 4261392092088933979

MojoGrimoire.Check.ReceiverPreservation.fieldless_elab 15995890946145149488

MojoGrimoire.Check.ReceiverPreservation.initial_params 9744939360935927601

MojoGrimoire.Check.ReceiverPreservation.receiver_body 2873906134409250336

MojoGrimoire.Check.ReceiverPreservation.checkOrigin_elab 8160264330482742161

MojoGrimoire.Check.ReceiverPreservation.checkSignature_deinit 12395210120569861557

MojoGrimoire.Check.ReceiverPreservation.KeepsUnowned 781361870162288872

MojoGrimoire.Check.ReceiverPreservation.initOwned 2126780766542689223

MojoGrimoire.Check.ReceiverPreservation.init_receiver 12426284933701812204

MojoGrimoire.Check.ReceiverPreservation.init_shape_result 17466567711271540327

MojoGrimoire.Check.ReceiverPreservation.init_types 11373488575510820236

MojoGrimoire.Check.ReceiverPreservation.init_flow 3007126232849911103

MojoGrimoire.Check.ReceiverPreservation.FieldwiseEnd 17865986660478099493

MojoGrimoire.Check.ReceiverPreservation.deinit_receiver 643291500908197190

MojoGrimoire.Check.ReceiverPreservation.deinit_types 8900326587174058935

MojoGrimoire.Check.ReceiverPreservation.deinit_flow 10712385708397178551
```
