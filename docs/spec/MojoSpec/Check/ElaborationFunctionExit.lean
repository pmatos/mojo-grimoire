import VersoManual
import MojoGrimoire.Check.ElaborationFunctionExit
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Parameters at the end of an empty body" =>

:::moduleDocs (fingerprint := "18278457423206991498")
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.Complete MojoGrimoire.Check.FunctionExitPreservation.complete_end MojoGrimoire.Check.FunctionExitPreservation.complete_param (fingerprint := "9433974717116912543")
A wholly initialized parameter can end. A consumed owned parameter can also end when it holds no value. A mutable parameter must remain whole for the caller. An output receiver starts in a distinct state and has its own obligation.
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.pure_forIn MojoGrimoire.Check.FunctionExitPreservation.complete_exit MojoGrimoire.Check.FunctionExitPreservation.EndState (fingerprint := "771701534829103440")
At an ordinary function exit, the mutable parameters must be initialized and every remaining owned value must be in a state in which it may end. Initialized ordinary parameters and fully consumed owned parameters satisfy these obligations together.
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.OwnedReady MojoGrimoire.Check.FunctionExitPreservation.consume MojoGrimoire.Check.FunctionExitPreservation.consume_map MojoGrimoire.Check.FunctionExitPreservation.consume_drops (fingerprint := "5853867661213257070")
Destroying one initialized owned parameter leaves the other bindings alone and preserves reachability and the recorded instantiations in the type and flow phases. A sequence of distinct eligible owned parameters can end in any order, with the final state still fit to return.
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.selected_owned MojoGrimoire.Check.FunctionExitPreservation.param_complete MojoGrimoire.Check.FunctionExitPreservation.empty_body_exit (fingerprint := "596017237096658486")
In an empty ordinary function the caller still needs each mutable argument. Only owned parameters whose type requires destruction are selected to end inside the body. After all of their destructions, reachability and instantiation events agree with entry, and the complete function exit is valid.
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.checked_empty (fingerprint := "13836678920411054117")
Against the same declarations, making parameter lifetimes explicit in an empty body gives exactly the original result. This includes a signature or reference-origin error, a missing return and the event sequence. The rule covers every ordinary parameter convention, both index policies, the folded-condition mode and both the type and ownership phases.
:::
