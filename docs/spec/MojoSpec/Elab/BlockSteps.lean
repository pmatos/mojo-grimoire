import VersoManual
import MojoGrimoire.Elab.BlockSteps
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Live slots at simple statements" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.BlockPlan.print_eq MojoGrimoire.Elab.BlockPlan.pack MojoGrimoire.Elab.BlockPlan.Agrees MojoGrimoire.Elab.BlockPlan.pack_eq MojoGrimoire.Elab.BlockPlan.push MojoGrimoire.Elab.BlockPlan.push_eq
*Definition.* Immediate operands of a print need no change.
A step agrees with the ordinary rule when both its ordered live
slots and its explicit statements agree. An ordered list can start
a new sequence of layers, or a step can add its uses and remove
its definitions in one layer.
:::

:::readable MojoGrimoire.Elab.BlockPlan.finish MojoGrimoire.Elab.BlockPlan.finish_eq MojoGrimoire.Elab.BlockPlan.ordinary MojoGrimoire.Elab.BlockPlan.ordinary_eq (pin := MojoGrimoire.Elab.dying) (pin := MojoGrimoire.Elab.dropGroups) (pin := MojoGrimoire.Elab.partlyMoved) (pin := MojoGrimoire.Elab.drops)
*Theorem.* After a statement, release the owned values it last used,
excluding those moved away, destroyed or consumed. Also release
newly defined owned values that are no longer live. Values kept until
the statement reads them die last. Destroy a partially moved slot
only if a value remains. A step that needs the full continuation
receives its slots in order.
:::

:::readable MojoGrimoire.Elab.BlockPlan.straight MojoGrimoire.Elab.BlockPlan.held_none MojoGrimoire.Elab.BlockPlan.retained_decl MojoGrimoire.Elab.BlockPlan.emitted MojoGrimoire.Elab.BlockPlan.straight_eq
*Theorem.* Where no proper parts have been assigned, a declaration
or a store to a variable removes the slots it defines before
adding its uses. A binding, discard or print only adds its uses.
The uses of an initializer include the slots its value reads and
the places that pointers of the declared type may point to.
A print includes the uses of every argument, even slots destroyed
inside an argument. When an argument needs the ordered continuation,
that list starts a fresh layer before the print adds its uses.
The uses determine which slots are live on entry and which can die
after the statement. A declaration without an initializer remains
unchanged.
:::

```pins
MojoGrimoire.Elab.BlockPlan.print_eq 4379512228725191658

MojoGrimoire.Elab.BlockPlan.pack 15090054929847668410

MojoGrimoire.Elab.BlockPlan.Agrees 13629823613556130071

MojoGrimoire.Elab.BlockPlan.pack_eq 11092315898398274423

MojoGrimoire.Elab.BlockPlan.push 10860350131931363927

MojoGrimoire.Elab.BlockPlan.push_eq 2697376529814097437

MojoGrimoire.Elab.BlockPlan.finish 12418554813814237640

MojoGrimoire.Elab.BlockPlan.finish_eq 5139657351419240774

MojoGrimoire.Elab.BlockPlan.ordinary 3979301685382307110

MojoGrimoire.Elab.BlockPlan.ordinary_eq 9858363487450361386

MojoGrimoire.Elab.BlockPlan.straight 7926099227138124773

MojoGrimoire.Elab.BlockPlan.held_none 14705953124101319363

MojoGrimoire.Elab.BlockPlan.retained_decl 17064840257612789736

MojoGrimoire.Elab.BlockPlan.emitted 13363456982465487320

MojoGrimoire.Elab.BlockPlan.straight_eq 11241307667677609711

MojoGrimoire.Elab.dying 9183451138066808978

MojoGrimoire.Elab.dropGroups 13447897717813883277

MojoGrimoire.Elab.partlyMoved 17698338459607962846

MojoGrimoire.Elab.drops 10563326353566814105
```
