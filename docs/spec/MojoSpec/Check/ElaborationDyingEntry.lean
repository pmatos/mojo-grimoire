import VersoManual
import MojoGrimoire.Check.ElaborationDyingEntry
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destroying owned parameters and dying fields on entry" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.Complete MojoGrimoire.Check.FunctionExitPreservation.complete_end MojoGrimoire.Check.FunctionExitPreservation.complete_param
A wholly initialized parameter can end. A consumed owned parameter can also end when it holds no value, and so can a variable destroyed field by field. A mutable parameter must remain whole for the caller. An output receiver starts in a distinct state and has its own obligation.
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.pure_forIn MojoGrimoire.Check.FunctionExitPreservation.complete_exit MojoGrimoire.Check.FunctionExitPreservation.EndState
At an ordinary function exit, the mutable parameters must be initialized and every remaining owned value must be in a state in which it may end. Initialized ordinary parameters, fully consumed owned parameters and variables destroyed field by field satisfy these obligations together.
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.OwnedReady MojoGrimoire.Check.FunctionExitPreservation.consume
Destroying one initialized owned parameter leaves the other bindings alone and preserves reachability and the recorded instantiations in the type and flow phases. When every variable may end before it, every variable may end after it.
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.SameFields MojoGrimoire.Check.FunctionExitPreservation.sameFields_refl MojoGrimoire.Check.FunctionExitPreservation.sameFields_elabProgram
Two programs agree on the fields of the structs of the first when each of its structs has the same fields in the second. A program agrees with itself and with its explicit form.
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.EntrySlot MojoGrimoire.Check.FunctionExitPreservation.visible_access MojoGrimoire.Check.FunctionExitPreservation.visible_moved MojoGrimoire.Check.FunctionExitPreservation.entry_map
The entry of a function destroys whole owned parameters and the fields of the variables destroyed field by field, each of these fields still held. A variable is never both. Any sequence of distinct such destructions succeeds in order, preserves reachability and the recorded instantiations, and when every variable may end before it, every variable may end after it.
:::

```pins
MojoGrimoire.Check.FunctionExitPreservation.Complete 1484739162996254073

MojoGrimoire.Check.FunctionExitPreservation.complete_end 7316459711054451721

MojoGrimoire.Check.FunctionExitPreservation.complete_param 5389909068259126472

MojoGrimoire.Check.FunctionExitPreservation.pure_forIn 141078584842607280

MojoGrimoire.Check.FunctionExitPreservation.complete_exit 11029128818912104440

MojoGrimoire.Check.FunctionExitPreservation.EndState 1060447026174346940

MojoGrimoire.Check.FunctionExitPreservation.OwnedReady 4125203211516795286

MojoGrimoire.Check.FunctionExitPreservation.consume 18306625279299521194

MojoGrimoire.Check.FunctionExitPreservation.SameFields 6416448987712320694

MojoGrimoire.Check.FunctionExitPreservation.sameFields_refl 6081779769096254670

MojoGrimoire.Check.FunctionExitPreservation.sameFields_elabProgram 5283089335256023281

MojoGrimoire.Check.FunctionExitPreservation.EntrySlot 18389199321632844320

MojoGrimoire.Check.FunctionExitPreservation.visible_access 11962210821550585011

MojoGrimoire.Check.FunctionExitPreservation.visible_moved 11884426498514567334

MojoGrimoire.Check.FunctionExitPreservation.entry_map 12759739690796522836
```
