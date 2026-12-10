import VersoManual
import MojoGrimoire.Check.ElaborationTypeBinary
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destructions around binary operations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.TypeCleanup.empty_end MojoGrimoire.Check.TypeCleanup.arith_drops MojoGrimoire.Check.TypeCleanup.arith_wrapped
An empty schedule gives back its type at once. An arithmetic operation or comparison with destructions is the same operation without them, followed by its destructions: those due once its operands are read, those due once it is done, and those due after the temporaries it borrows end, in that order. In a quiet state outside instantiation, when those places are destructible, it has the type of the operation without them and keeps the shape of the state.
:::

:::readable MojoGrimoire.Check.TypeCleanup.zip_aligned MojoGrimoire.Check.TypeCleanup.join_aligned
Joining two aligned lists of bindings position by position, keeping each binding's name, type and access, gives a list aligned with the first. The join of two states of aligned bindings, at the end of two paths, is aligned with the first.
:::

:::readable MojoGrimoire.Check.TypeCleanup.logic_quiet MojoGrimoire.Check.TypeCleanup.operandCheck MojoGrimoire.Check.TypeCleanup.logic_drops
A short-circuit operation checks both lifetimes of its hidden cells: the short path ends the cells that the right operand would not fill and those of the left operand, and the long path ends the left operand's cells and then checks the right operand. In a quiet state outside instantiation, with destructible places on both paths, the long path's destructions keep the shape. When the right operand then keeps the shape too, the joined state has that operand's shape and the operation's type. The operation with destructions and the same operation without them run one and the same check of their operands, given only that lifetime check: with the destructions, or with none.
:::

```pins
MojoGrimoire.Check.TypeCleanup.empty_end 11871949678283149692

MojoGrimoire.Check.TypeCleanup.arith_drops 6133791631929974404

MojoGrimoire.Check.TypeCleanup.arith_wrapped 8436884067602236900

MojoGrimoire.Check.TypeCleanup.zip_aligned 4414536546190696774

MojoGrimoire.Check.TypeCleanup.join_aligned 2797582964872976866

MojoGrimoire.Check.TypeCleanup.logic_quiet 7587092351126081290

MojoGrimoire.Check.TypeCleanup.operandCheck 15905066921427071899

MojoGrimoire.Check.TypeCleanup.logic_drops 299282335576115456
```
