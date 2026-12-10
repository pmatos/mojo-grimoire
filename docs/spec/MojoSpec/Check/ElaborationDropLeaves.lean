import VersoManual
import MojoGrimoire.Check.ElaborationDropLeaves
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Leaves of a wrapped expression" =>

:::moduleDocs
:::

Integer, Boolean and string literals, places, transfers and filled hidden cells keep their form in a wrapping, around a wrapping of their place or value, so the wrapped check runs the same steps on the wrapped place or value. A hidden cell that the source fills is visible, owned and of the value's type, so it is in a state of the same shape too, and filling it there keeps the shape.

:::readable MojoGrimoire.Check.TypeCleanup.int_step MojoGrimoire.Check.TypeCleanup.bool_step MojoGrimoire.Check.TypeCleanup.str_step
An integer or a Boolean literal tracks itself, and a string literal outside `print` is rejected in both.
:::

:::readable MojoGrimoire.Check.TypeCleanup.place_step MojoGrimoire.Check.TypeCleanup.transfer_step
A wrapping of a place, and of a transfer, tracks the place, and the transfer, when the induction holds below its measure.
:::

:::readable MojoGrimoire.Check.TypeCleanup.follows_checkTemp MojoGrimoire.Check.TypeCleanup.tracks_checkTemp
Filling a hidden cell follows itself in two quiet states of the same shape, either way round, so it tracks itself.
:::

:::readable MojoGrimoire.Check.TypeCleanup.scalarLit MojoGrimoire.Check.TypeCleanup.scalar_wraps MojoGrimoire.Check.TypeCleanup.cell_step
*Definition: a scalar literal.* An expression is a scalar literal when it is a literal of one `Int`. A wrapping is a scalar literal exactly when the expression it wraps is, so a filled cell around a wrapping of its value takes the same branch, and tracks the cell when the induction holds below its measure.
:::

```pins
MojoGrimoire.Check.TypeCleanup.int_step 16809848213174616986

MojoGrimoire.Check.TypeCleanup.bool_step 13821126555344595961

MojoGrimoire.Check.TypeCleanup.str_step 13242949205113755113

MojoGrimoire.Check.TypeCleanup.place_step 2368138737090821310

MojoGrimoire.Check.TypeCleanup.transfer_step 2227546799610720552

MojoGrimoire.Check.TypeCleanup.follows_checkTemp 8533194088238609521

MojoGrimoire.Check.TypeCleanup.tracks_checkTemp 3557599006936962649

MojoGrimoire.Check.TypeCleanup.scalarLit 12739761067440530892

MojoGrimoire.Check.TypeCleanup.scalar_wraps 13106805042489496558

MojoGrimoire.Check.TypeCleanup.cell_step 754282049334526427
```
