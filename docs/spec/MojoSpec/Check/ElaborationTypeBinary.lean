import VersoManual
import MojoGrimoire.Check.ElaborationTypeBinary
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destructions around binary operations" =>

:::moduleDocs (fingerprint := "1996484303983122626")
:::

:::readable MojoGrimoire.Check.TypeCleanup.empty_end MojoGrimoire.Check.TypeCleanup.arith_drops MojoGrimoire.Check.TypeCleanup.arith_wrapped (fingerprint := "10645256800683723528")
An empty schedule gives back its type at once. An arithmetic operation or comparison with destructions is the same operation without them, followed by its destructions: those due once its operands are read, those due once it is done, and those due after the temporaries it borrows end, in that order. In a quiet state outside instantiation, when those places are destructible, it has the type of the operation without them and keeps the shape of the state.
:::

:::readable MojoGrimoire.Check.TypeCleanup.zip_aligned MojoGrimoire.Check.TypeCleanup.join_aligned (fingerprint := "7472188554196314423")
Joining two aligned lists of bindings position by position, keeping each binding's name, type and access, gives a list aligned with the first. The join of two states of aligned bindings, at the end of two paths, is aligned with the first.
:::

:::readable MojoGrimoire.Check.TypeCleanup.logic_quiet MojoGrimoire.Check.TypeCleanup.operandCheck MojoGrimoire.Check.TypeCleanup.logic_drops (fingerprint := "5673299517055469457")
A short-circuit operation checks both lifetimes of its hidden cells: the short path ends the cells that the right operand would not fill and those of the left operand, and the long path ends the left operand's cells and then checks the right operand. In a quiet state outside instantiation, with destructible places on both paths, the long path's destructions keep the shape. When the right operand then keeps the shape too, the joined state has that operand's shape and the operation's type. The operation with destructions and the same operation without them run one and the same check of their operands, given only that lifetime check: with the destructions, or with none.
:::
