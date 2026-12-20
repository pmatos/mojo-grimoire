import VersoManual
import MojoGrimoire.Elab.Dying
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Dying`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Parameters that die field by field: readable blocks" =>

:::moduleDocs
:::

A method that takes `deinit self`, or a `deinit` argument of type `Self`,
consumes that value. Mojo destroys it field by field, as it destroys the
`self` of a `__deinit__`: each field still held dies after its own last
use, a field moved out is not destroyed, and the struct's own `__deinit__`
never runs.

:::readable MojoGrimoire.Elab.firstFields MojoGrimoire.Elab.dyingFields MojoGrimoire.Elab.dyingParams MojoGrimoire.Elab.keptParts MojoGrimoire.Elab.keptParts_nil
*Definition: parameters that die field by field.* A `deinit` parameter
whose type is a struct the program declares dies field by field, each
field of its struct a slot of its own, each name once. An assigned part
of such a parameter that is a whole field is not a part of its own: the
field is already a slot. A part below a field, `x.a.b`, is a part of its
own, below the field's slot, so its old value dies at its own last use.
:::

:::readable MojoGrimoire.Elab.dyingSlots MojoGrimoire.Elab.ownedSlots
*Definition: the slots a function owns.* A function owns its `var` and
`mut` parameters whole, and the fields of each `deinit` parameter whose
values are dropped. When several die at once, the parameters die the last
first, and the fields of one parameter in the order of the struct's
fields.
:::

:::readable MojoGrimoire.Elab.dyingSlots_nil MojoGrimoire.Elab.dyingParams_nil MojoGrimoire.Elab.ownedSlots_eq
*Theorem: no parameter dies field by field.* Without a `deinit`
parameter, no parameter dies field by field, and the slots a function owns
are its `var` and `mut` parameters, the last first.
:::

:::readable MojoGrimoire.Elab.firstFields_nodup MojoGrimoire.Elab.mem_firstFields MojoGrimoire.Elab.root_of_ownedSlot MojoGrimoire.Elab.paramOwned_nodup MojoGrimoire.Elab.ownedSlots_nodup MojoGrimoire.Elab.mem_ownedSlots
*Theorem: the owned slots are distinct.* When the parameters' names are
distinct, so are the slots a function owns. Each is a whole `var` or
`mut` parameter whose value is dropped, or a field of the struct of a
`deinit` parameter.
:::

:::readable MojoGrimoire.Elab.oldWholeDrop MojoGrimoire.Elab.wholeDrops
*Definition: a `deinit` parameter assigned whole.* A method that assigns
its `deinit` parameter whole, at the top of its body, destroys the old
value whole, its `__deinit__` and then its fields, as the old value of a
variable dies: after the last statement before the assignment that uses
one of its fields, or before the body when none does. The new value then
dies field by field. So `self = Pair(1, 2)` in a method that takes
`deinit self` runs the `__deinit__` of the old value first.
:::

```pins
MojoGrimoire.Elab.firstFields 10297146945040103756

MojoGrimoire.Elab.dyingFields 17665406755832908890

MojoGrimoire.Elab.dyingParams 3079275396846566528

MojoGrimoire.Elab.keptParts 9448967027727715138

MojoGrimoire.Elab.keptParts_nil 8795883295517058344

MojoGrimoire.Elab.dyingSlots 13073746096102289463

MojoGrimoire.Elab.ownedSlots 16212873251602986989

MojoGrimoire.Elab.dyingSlots_nil 7167580682452410182

MojoGrimoire.Elab.dyingParams_nil 8244521148954839914

MojoGrimoire.Elab.ownedSlots_eq 4288679667294679301

MojoGrimoire.Elab.firstFields_nodup 16561532292336936137

MojoGrimoire.Elab.mem_firstFields 14217381137772212854

MojoGrimoire.Elab.root_of_ownedSlot 1714873266754432088

MojoGrimoire.Elab.paramOwned_nodup 12192691978258037766

MojoGrimoire.Elab.ownedSlots_nodup 2385806788247338844

MojoGrimoire.Elab.mem_ownedSlots 9963969040889955175

MojoGrimoire.Elab.oldWholeDrop 11208261703501094991

MojoGrimoire.Elab.wholeDrops 14814891236189478930
```
