import VersoManual
import MojoGrimoire.Check.ElaborationReceiverBodies
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Initializers and destructors in the explicit program" =>

:::moduleDocs (fingerprint := "1925977886496153402")
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.ReceiverBlocks MojoGrimoire.Check.ReceiverPreservation.exit_inactive MojoGrimoire.Check.ReceiverPreservation.bodyRun MojoGrimoire.Check.ReceiverPreservation.checkBody_run MojoGrimoire.Check.ReceiverPreservation.initial_params (fingerprint := "12954048093844533946")
The rest of a receiver's body is its block. A simulation of the block relates an accepted source block, whose return passes where its end is reachable, to an accepted explicit block that reaches its end exactly when the source block does, where the tests of a return apply exactly when they apply in the source, whose bindings other than the receiver pass those tests whenever all of the source's bindings do, and whose receiver, where those tests apply, is related to the source's.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.receiver_body (fingerprint := "16298368228958635678")
Given such a simulation and a relation that carries the receiver's tests over, an accepted receiver body gives the same result in the explicit program: it returns nothing, so no return is missing, and where its end is reachable its return passes.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.checkOrigin_elab MojoGrimoire.Check.ReceiverPreservation.checkSignature_deinit MojoGrimoire.Check.ReceiverPreservation.KeepsUnowned MojoGrimoire.Check.ReceiverPreservation.initOwned MojoGrimoire.Check.ReceiverPreservation.init_receiver MojoGrimoire.Check.ReceiverPreservation.init_shape_result MojoGrimoire.Check.ReceiverPreservation.init_types MojoGrimoire.Check.ReceiverPreservation.init_flow (fingerprint := "15735849733222001426")
An initializer keeps its signature, origin and shape and returns nothing. When every parameter of the receiver's name is an `out` parameter and the body declares no slot of that name, the receiver roots no owned slot, so a simulation that keeps the record of every binding rooting no owned slot keeps the receiver's record. Its type and ownership results then carry over given the simulation of its block.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.FieldwiseEnd MojoGrimoire.Check.ReceiverPreservation.deinit_receiver MojoGrimoire.Check.ReceiverPreservation.deinit_types MojoGrimoire.Check.ReceiverPreservation.deinit_flow (fingerprint := "1177285775178840399")
A destructor keeps its signature, so its results carry over given a simulation of its block and a relation between the two receivers that carries the destructor's tests of a return over. One such relation is that the explicit receiver ends destroyed field by field, which passes those tests whatever the source's receiver was; it does not hold when the destructor moves its receiver out whole.
:::
