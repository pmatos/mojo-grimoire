import VersoManual
import MojoGrimoire.Elab.BlockNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Order of local slots" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.BlockPlan.names MojoGrimoire.Elab.BlockPlan.namesBlock MojoGrimoire.Elab.BlockPlan.names_eq MojoGrimoire.Elab.BlockPlan.namesBlock_eq MojoGrimoire.Elab.BlockPlan.locals MojoGrimoire.Elab.BlockPlan.locals_eq
*Definition.* A declaration contributes its owned slots before
later declarations. The first arm of a branch precedes the second,
and a loop contributes the declarations of its body. The first
declaration of each owned slot determines its position.
:::

:::readable MojoGrimoire.Elab.BlockPlan.repeated MojoGrimoire.Elab.BlockPlan.repeated_eq
*Theorem.* Each name declared again occurs in the list of repeated
names once for each declaration except the last. This includes
declarations that own no slot.
:::

:::readable MojoGrimoire.Elab.BlockPlan.unpacked MojoGrimoire.Elab.BlockPlan.reorder MojoGrimoire.Elab.BlockPlan.stable MojoGrimoire.Elab.BlockPlan.next MojoGrimoire.Elab.BlockPlan.next_correct
*Theorem.* A declaration can change destruction order only for a
repeated name or for a value taken from a hidden tuple. In either
case the new order supplies the positions of all occurrences.
:::

:::readable MojoGrimoire.Elab.BlockPlan.withParts MojoGrimoire.Elab.BlockPlan.withParts_eq MojoGrimoire.Elab.BlockPlan.orphans MojoGrimoire.Elab.BlockPlan.orphans_eq MojoGrimoire.Elab.BlockPlan.order MojoGrimoire.Elab.BlockPlan.order_eq
*Definition.* Each slot is followed by its assigned parts. A
part whose root has no declared slot precedes the declared slots.
The pending result comes first. The parameter group includes the
parts without a declared root and the parts of each parameter.
Equal entries retain their separate positions.
:::

```pins
MojoGrimoire.Elab.BlockPlan.names 14332711245955261435

MojoGrimoire.Elab.BlockPlan.namesBlock 3925404525477613683

MojoGrimoire.Elab.BlockPlan.names_eq 367819144932376565

MojoGrimoire.Elab.BlockPlan.namesBlock_eq 12760244216371428557

MojoGrimoire.Elab.BlockPlan.locals 10432484952209139296

MojoGrimoire.Elab.BlockPlan.locals_eq 6908535546239793317

MojoGrimoire.Elab.BlockPlan.repeated 12566013341718931573

MojoGrimoire.Elab.BlockPlan.repeated_eq 4061669220436462409

MojoGrimoire.Elab.BlockPlan.unpacked 297694574942139746

MojoGrimoire.Elab.BlockPlan.reorder 6186662377305515681

MojoGrimoire.Elab.BlockPlan.stable 14030107403635590774

MojoGrimoire.Elab.BlockPlan.next 5403490854432879126

MojoGrimoire.Elab.BlockPlan.next_correct 7879769582888954624

MojoGrimoire.Elab.BlockPlan.withParts 12415617418919522836

MojoGrimoire.Elab.BlockPlan.withParts_eq 8920536757761695019

MojoGrimoire.Elab.BlockPlan.orphans 4515049774953239890

MojoGrimoire.Elab.BlockPlan.orphans_eq 8688816295999394537

MojoGrimoire.Elab.BlockPlan.order 16662074206033437900

MojoGrimoire.Elab.BlockPlan.order_eq 4493986334813922394
```
