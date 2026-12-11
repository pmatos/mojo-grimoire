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

:::readable MojoGrimoire.Check.FunctionExitPreservation.OwnedReady MojoGrimoire.Check.FunctionExitPreservation.OwnedReady.ready MojoGrimoire.Check.FunctionExitPreservation.consume
Destroying one whole, initialized parameter held with owned or mutable access leaves the other bindings alone and preserves reachability and the recorded instantiations in the type and flow phases. When the parameter is owned and every variable may end before it, every variable may end after it.
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.SameFields MojoGrimoire.Check.FunctionExitPreservation.sameFields_refl MojoGrimoire.Check.FunctionExitPreservation.sameFields_elabProgram
Two programs agree on the fields of the structs of the first when each of its structs has the same fields in the second. A program agrees with itself and with its explicit form.
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.EntrySlot MojoGrimoire.Check.FunctionExitPreservation.visible_access MojoGrimoire.Check.FunctionExitPreservation.visible_moved MojoGrimoire.Check.FunctionExitPreservation.entry_map
The entry of a function destroys whole owned or mutable parameters and the fields of the variables destroyed field by field, each of these fields still held. A variable is never both. Any sequence of distinct such destructions succeeds in order and preserves reachability and the recorded instantiations; when each whole parameter among them is owned and every variable may end before it, every variable may end after it.
:::

```pins
MojoGrimoire.Check.FunctionExitPreservation.Complete 1484739162996254073

MojoGrimoire.Check.FunctionExitPreservation.complete_end 7316459711054451721

MojoGrimoire.Check.FunctionExitPreservation.complete_param 5389909068259126472

MojoGrimoire.Check.FunctionExitPreservation.pure_forIn 141078584842607280

MojoGrimoire.Check.FunctionExitPreservation.complete_exit 11029128818912104440

MojoGrimoire.Check.FunctionExitPreservation.EndState 1060447026174346940

MojoGrimoire.Check.FunctionExitPreservation.OwnedReady 4125203211516795286

MojoGrimoire.Check.FunctionExitPreservation.consume 14895428450678584715

MojoGrimoire.Check.FunctionExitPreservation.SameFields 6416448987712320694

MojoGrimoire.Check.FunctionExitPreservation.sameFields_refl 6081779769096254670

MojoGrimoire.Check.FunctionExitPreservation.sameFields_elabProgram 5283089335256023281

MojoGrimoire.Check.FunctionExitPreservation.EntrySlot 1857387448849822720

MojoGrimoire.Check.FunctionExitPreservation.visible_access 15861490367375836683

MojoGrimoire.Check.FunctionExitPreservation.visible_moved 16633384258646163257

MojoGrimoire.Check.FunctionExitPreservation.entry_map 8575966515833187222

MojoGrimoire.Check.FunctionExitPreservation.OwnedReady.ready 3281034451800522712
```
