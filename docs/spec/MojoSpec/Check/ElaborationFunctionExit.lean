import VersoManual
import MojoGrimoire.Check.ElaborationFunctionExit
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Parameters at the end of an empty body" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.Complete MojoGrimoire.Check.FunctionExitPreservation.complete_end MojoGrimoire.Check.FunctionExitPreservation.complete_param
A wholly initialized parameter can end. A consumed owned parameter can also end when it holds no value. A mutable parameter must remain whole for the caller. An output receiver starts in a distinct state and has its own obligation.
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.pure_forIn MojoGrimoire.Check.FunctionExitPreservation.complete_exit MojoGrimoire.Check.FunctionExitPreservation.EndState
At an ordinary function exit, the mutable parameters must be initialized and every remaining owned value must be in a state in which it may end. Initialized ordinary parameters and fully consumed owned parameters satisfy these obligations together.
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.OwnedReady MojoGrimoire.Check.FunctionExitPreservation.consume MojoGrimoire.Check.FunctionExitPreservation.consume_map MojoGrimoire.Check.FunctionExitPreservation.consume_drops
Destroying one initialized owned parameter leaves the other bindings alone and preserves reachability and the recorded instantiations in the type and flow phases. A sequence of distinct eligible owned parameters can end in any order, with the final state still fit to return.
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.selected_owned MojoGrimoire.Check.FunctionExitPreservation.param_complete MojoGrimoire.Check.FunctionExitPreservation.empty_body_exit
In an empty ordinary function the caller still needs each mutable argument. Only owned parameters whose type requires destruction are selected to end inside the body. After all of their destructions, reachability and instantiation events agree with entry, and the complete function exit is valid.
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.checked_empty
Against the same declarations, making parameter lifetimes explicit in an empty body gives exactly the original result. This includes a signature or reference-origin error, a missing return and the event sequence. The rule covers every ordinary parameter convention, both index policies, the folded-condition mode and both the type and ownership phases.
:::

```pins
MojoGrimoire.Check.FunctionExitPreservation.Complete 14938800496181161278

MojoGrimoire.Check.FunctionExitPreservation.complete_end 7316459711054451721

MojoGrimoire.Check.FunctionExitPreservation.complete_param 5389909068259126472

MojoGrimoire.Check.FunctionExitPreservation.pure_forIn 141078584842607280

MojoGrimoire.Check.FunctionExitPreservation.complete_exit 11029128818912104440

MojoGrimoire.Check.FunctionExitPreservation.EndState 1060447026174346940

MojoGrimoire.Check.FunctionExitPreservation.OwnedReady 4125203211516795286

MojoGrimoire.Check.FunctionExitPreservation.consume 6358836517942676418

MojoGrimoire.Check.FunctionExitPreservation.consume_drops 16940046740778997240

MojoGrimoire.Check.FunctionExitPreservation.selected_owned 1424529972352851961

MojoGrimoire.Check.FunctionExitPreservation.param_complete 4067025977514887874

MojoGrimoire.Check.FunctionExitPreservation.empty_body_exit 1879142942271946603

MojoGrimoire.Check.FunctionExitPreservation.checked_empty 13836678920411054117

MojoGrimoire.Check.FunctionExitPreservation.consume_map 9167727198922683305
```
