import VersoManual
import MojoGrimoire.Check.ElaborationDropLeaves
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Leaves of a wrapped expression" =>

:::moduleDocs (fingerprint := "3879912696559901985")
:::

Integer, Boolean and string literals, places, transfers and filled hidden cells keep their form in a wrapping, around a wrapping of their place or value, so the wrapped check runs the same steps on the wrapped place or value. A hidden cell that the source fills is visible, owned and of the value's type, so it is in a state of the same shape too, and filling it there keeps the shape.

:::readable MojoGrimoire.Check.TypeCleanup.int_step MojoGrimoire.Check.TypeCleanup.bool_step MojoGrimoire.Check.TypeCleanup.str_step (fingerprint := "6534472447648718944")
An integer or a Boolean literal follows itself, and a string literal outside `print` is rejected.
:::

:::readable MojoGrimoire.Check.TypeCleanup.place_step MojoGrimoire.Check.TypeCleanup.transfer_step (fingerprint := "10488536274553967764")
A wrapping of a place, and of a transfer, follows the place, and the transfer, when the induction holds below its measure.
:::

:::readable MojoGrimoire.Check.TypeCleanup.follows_checkTemp (fingerprint := "8533194088238609521")
Filling a hidden cell follows itself in two quiet states of the same shape.
:::

:::readable MojoGrimoire.Check.TypeCleanup.scalarLit MojoGrimoire.Check.TypeCleanup.scalar_wraps MojoGrimoire.Check.TypeCleanup.cell_step (fingerprint := "12365434728709786251")
*Definition: a scalar literal.* An expression is a scalar literal when it is a literal of one `Int`. A wrapping is a scalar literal exactly when the expression it wraps is, so a filled cell around a wrapping of its value takes the same branch, and follows the cell when the induction holds below its measure.
:::
