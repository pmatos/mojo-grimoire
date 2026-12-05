import VersoManual
import MojoGrimoire.Check.ElaborationTypeElem
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Places through an element of an Int" =>

:::moduleDocs (fingerprint := "10506977158026636783")
:::

:::readable MojoGrimoire.Check.TypeCleanup.indexed_reads MojoGrimoire.Check.TypeCleanup.try_fails (fingerprint := "16694487338475439109")
Whether a place goes through an element of an `Int` is found without changing anything. A failing action under a handler runs the handler from the state before the action.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Excused MojoGrimoire.Check.TypeCleanup.elem_excused (fingerprint := "7373529783254279248")
A place passed to a `mut` or `ref` parameter, or assigned in place, that goes through an element of an `Int` has its indices checked again with every check on. The place is accepted when that check fails in a later phase than the current one, other than by a constant index out of bounds into a place of type `Int`. Without every check on, the place is then accepted and nothing changes.
:::

:::readable MojoGrimoire.Check.TypeCleanup.shape_extends MojoGrimoire.Check.TypeCleanup.indexed_shape MojoGrimoire.Check.TypeCleanup.elem_plain MojoGrimoire.Check.TypeCleanup.plain_same (fingerprint := "14096192923313287958")
The shape of a place depends only on the declared types of the visible bindings. A place that goes through no element of an `Int` is accepted and nothing changes. It still goes through none after any change that keeps the shape of the state.
:::
