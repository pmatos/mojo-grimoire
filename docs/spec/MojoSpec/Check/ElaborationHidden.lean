import VersoManual
import MojoGrimoire.Check.ElaborationHidden
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Hidden cells in the type pass" =>

:::moduleDocs (fingerprint := "14822071357162321278")
:::

The explicit form of a statement declares a hidden variable for each temporary that a returned reference may point into, fills it where the temporary is made, and destroys it once the reference is no longer used. In the type pass these cells are the only bindings that the explicit form adds. A source state and an explicit state correspond when the explicit one agrees with the source on everything but its variables, and its variables, with the hidden cells left out, agree with the source's in name, declared type and access mode, position by position.

:::readable MojoGrimoire.Check.TypeCleanup.erase MojoGrimoire.Check.TypeCleanup.Erased (fingerprint := "5232131396898676172")
*Definition: correspondence up to hidden cells.* Erasing a list of bindings keeps those whose names are not hidden. A source state and an explicit state correspond when the source's bindings are aligned with the explicit state's erased bindings, and the explicit state is the source state with its own bindings.
:::

:::readable MojoGrimoire.Check.TypeCleanup.erase_aligned MojoGrimoire.Check.TypeCleanup.erase_names MojoGrimoire.Check.TypeCleanup.aligned_plain MojoGrimoire.Check.TypeCleanup.Erased.plain MojoGrimoire.Check.TypeCleanup.find_erase (fingerprint := "2759180886244447726")
Erasing keeps aligned lists aligned and leaves no hidden name. A list aligned with one that has no hidden name has none either, so a source state in correspondence has no hidden binding. A name that is not hidden is found in the same binding with or without the hidden ones.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Erased.step (fingerprint := "8368832450330573251")
The correspondence survives a step of each state that keeps its shape.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Erased.extends MojoGrimoire.Check.TypeCleanup.Erased.back MojoGrimoire.Check.TypeCleanup.Erased.silent MojoGrimoire.Check.TypeCleanup.Erased.phase MojoGrimoire.Check.TypeCleanup.Erased.legal (fingerprint := "6103736287151846867")
In corresponding states, every binding visible in the source state has a visible binding in the explicit state with the same declared type and access mode, and a name that is not hidden finds a binding in the explicit state only if it finds one with the same declaration in the source. The explicit state is quiet when the source is, and outside instantiation when the source is. A place that may be destroyed in the source state may be destroyed in the explicit one.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Erased.declare MojoGrimoire.Check.TypeCleanup.cell_legal (fingerprint := "16410195703190487182")
Declaring the hidden cells of a statement before it keeps the correspondence with the source state at that statement, where both records of changes start empty. An owned hidden cell, like any owned variable, may be destroyed.
:::

:::readable MojoGrimoire.Check.TypeCleanup.set_found MojoGrimoire.Check.TypeCleanup.fill_cell (fingerprint := "866833596469807498")
Replacing the binding a name finds by one with the same name, declared type and access mode keeps the shape of the state. In a quiet state, filling a visible owned hidden cell with a value of its declared type succeeds, gives that type, and keeps the shape.
:::

:::readable MojoGrimoire.Check.TypeCleanup.temp_fill MojoGrimoire.Check.TypeCleanup.temp_step (fingerprint := "12683905313364604616")
Unless its value is an `Int` of one element passed to a borrowing parameter, which is checked alone and fills nothing, a filled cell checks its value and then fills the cell. So when the value is accepted with the cell's declared type, in a quiet state that still sees the cell, the whole is accepted with that type and keeps the shape of the state the value left.
:::
