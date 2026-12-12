import VersoManual
import MojoGrimoire.Check.ElaborationHidden
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Hidden cells in the type pass" =>

:::moduleDocs
:::

The explicit form of a statement declares a hidden variable for each temporary that a returned reference may point into, fills it where the temporary is made, and destroys it once the reference is no longer used. In the type pass these cells are the only bindings that the explicit form adds. A source state and an explicit state correspond when the explicit one agrees with the source on everything but its variables, and its variables, with the hidden cells left out, agree with the source's in name, declared type and access mode, position by position.

:::readable MojoGrimoire.Check.TypeCleanup.erase MojoGrimoire.Check.TypeCleanup.Erased
*Definition: correspondence up to hidden cells.* Erasing a list of bindings keeps those whose names are not hidden. A source state and an explicit state correspond when the source's bindings are aligned with the explicit state's erased bindings, and the explicit state is the source state with its own bindings.
:::

:::readable MojoGrimoire.Check.TypeCleanup.erase_aligned MojoGrimoire.Check.TypeCleanup.erase_names MojoGrimoire.Check.TypeCleanup.aligned_plain MojoGrimoire.Check.TypeCleanup.Erased.plain MojoGrimoire.Check.TypeCleanup.find_erase
Erasing keeps aligned lists aligned and leaves no hidden name. A list aligned with one that has no hidden name has none either, so a source state in correspondence has no hidden binding. A name that is not hidden is found in the same binding with or without the hidden ones.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Erased.step
The correspondence survives a step of each state that keeps its shape.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Erased.extends MojoGrimoire.Check.TypeCleanup.Erased.back MojoGrimoire.Check.TypeCleanup.Erased.legal
In corresponding states, every binding visible in the source state has a visible binding in the explicit state with the same declared type and access mode, and a name that is not hidden finds a binding in the explicit state only if it finds one with the same declaration in the source. A place that may be destroyed in the source state may be destroyed in the explicit one.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Erased.declare MojoGrimoire.Check.TypeCleanup.cell_legal
Declaring the hidden cells of a statement before it keeps the correspondence with the source state at that statement, where both records of changes start empty. An owned hidden cell, like any owned variable, may be destroyed.
:::

:::readable MojoGrimoire.Check.TypeCleanup.set_found MojoGrimoire.Check.TypeCleanup.fill_cell
Replacing the binding a name finds by one with the same name, declared type and access mode keeps the shape of the state. In a quiet state, filling a visible owned hidden cell with a value of its declared type, or of a function type that converts to it, succeeds, gives that type, and keeps the shape.
:::

:::readable MojoGrimoire.Check.TypeCleanup.temp_fill MojoGrimoire.Check.TypeCleanup.temp_step
Unless its value is an `Int` of one element passed to a borrowing parameter, which is checked alone and fills nothing, a filled cell checks its value and then fills the cell. So when the value is accepted with the cell's declared type, in a quiet state that still sees the cell, the whole is accepted with that type and keeps the shape of the state the value left.
:::

```pins
MojoGrimoire.Check.TypeCleanup.erase 4211470366053784750

MojoGrimoire.Check.TypeCleanup.Erased 12057780785635371910

MojoGrimoire.Check.TypeCleanup.erase_aligned 14587283704485858129

MojoGrimoire.Check.TypeCleanup.erase_names 9605846687325388276

MojoGrimoire.Check.TypeCleanup.aligned_plain 3473824992544401861

MojoGrimoire.Check.TypeCleanup.Erased.plain 13943779357408578074

MojoGrimoire.Check.TypeCleanup.find_erase 16927108560037213020

MojoGrimoire.Check.TypeCleanup.Erased.step 8368832450330573251

MojoGrimoire.Check.TypeCleanup.Erased.extends 14697392951358737867

MojoGrimoire.Check.TypeCleanup.Erased.back 16551254173241191611

MojoGrimoire.Check.TypeCleanup.Erased.legal 3036014850996675332

MojoGrimoire.Check.TypeCleanup.Erased.declare 1548842749331795806

MojoGrimoire.Check.TypeCleanup.cell_legal 4506409244948549150

MojoGrimoire.Check.TypeCleanup.set_found 3640094175963692183

MojoGrimoire.Check.TypeCleanup.fill_cell 9969877006368271524

MojoGrimoire.Check.TypeCleanup.temp_fill 1489050132797951475

MojoGrimoire.Check.TypeCleanup.temp_step 1728408679995520396
```
