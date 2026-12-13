import VersoManual
import MojoGrimoire.Soundness.FrameCell
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The cells of frame variables" =>

:::moduleDocs
:::

A scalar or list local occupies the root of a cell that holds a blank or a complete value of its type. A borrowed struct or a mutable scalar field can occupy a part of a struct cell. A reference bound with `ref` has no cell of its own.

:::readable MojoGrimoire.Soundness.scalarBinding MojoGrimoire.Soundness.varBinding MojoGrimoire.Soundness.partBinding MojoGrimoire.Soundness.ScalarAccess.free MojoGrimoire.Soundness.varBinding_owned
The binding of a variable names a part of a cell. The function owns the binding exactly when it owns the variable. In particular it borrows its `read` and `mut` parameters.
:::

:::readable MojoGrimoire.Soundness.ScalarCell MojoGrimoire.Soundness.BorrowCell MojoGrimoire.Soundness.BorrowCell.free MojoGrimoire.Soundness.ValueTy.local MojoGrimoire.Soundness.ScalarCell.notStruct
*Definition: the cell of a variable.* A cell belongs to a variable, owned, `read` or `mut`, of an `Int`, a `Bool` or a list of either, and holds a blank or a complete value of the variable's type. A borrowed scalar or list is always complete. Definite initialization and definite emptiness each restrict its contents. A part borrowed from a struct cell holds a whole value of the parameter's type. A `read` parameter borrows a struct. With mutable field arguments enabled a `mut` parameter can borrow a struct or a scalar field. Neither owns the cell. A value type that is a local's type is `Int` or `Bool`, and the root cell of a scalar or list local holds no struct.
:::

:::readable MojoGrimoire.Soundness.CellsApart MojoGrimoire.Soundness.RefBinding MojoGrimoire.Soundness.Aligned.mem MojoGrimoire.Soundness.CellsApart.aligned
The cells of two variables of different names, neither a reference, are apart when they overlap only if both are `read`. The binding of a reference bound with `ref` is one the function does not own, and it writes through to its referent. A variable of the second of two lists of variables with the same names, types and access, in order, has one of the same name, type and access in the first. Whether cells are apart depends only on the names and the access of the variables, so it carries over from one such list to the other.
:::

:::readable MojoGrimoire.Soundness.lookup_mem MojoGrimoire.Soundness.lookup_of_mem MojoGrimoire.Soundness.lookup_append_out MojoGrimoire.Soundness.lookup_cons_ne
A successful lookup returns a binding in the environment. If the names are distinct, looking up each binding's name returns that binding. Prepending a binding or a list of bindings with other names leaves the lookup unchanged.
:::

:::readable MojoGrimoire.Soundness.ScalarCell.filled
A complete scalar or list can occupy a cell of its type whenever the variable is not definitely empty.
:::

:::readable MojoGrimoire.Soundness.ScalarCell.overwrite
A cell that held a scalar fits its variable when it comes to hold another scalar of the same type.
:::

```pins
MojoGrimoire.Soundness.ScalarCell.filled 2642673624247957293

MojoGrimoire.Soundness.scalarBinding 15765976995673104026

MojoGrimoire.Soundness.varBinding 10132806285972544935

MojoGrimoire.Soundness.partBinding 2647491845020884910

MojoGrimoire.Soundness.ScalarAccess.free 16916282979126520886

MojoGrimoire.Soundness.varBinding_owned 17374299713846980631

MojoGrimoire.Soundness.ScalarCell 10399593586162391927

MojoGrimoire.Soundness.ValueTy.local 9320968494074189109

MojoGrimoire.Soundness.ScalarCell.notStruct 8646237946607017046

MojoGrimoire.Soundness.CellsApart 6766386812207415229

MojoGrimoire.Soundness.RefBinding 14491738711031404120

MojoGrimoire.Soundness.Aligned.mem 8852426042109255396

MojoGrimoire.Soundness.CellsApart.aligned 1217107666636225280

MojoGrimoire.Soundness.lookup_mem 8341881364684093760

MojoGrimoire.Soundness.lookup_of_mem 11558196837268127203

MojoGrimoire.Soundness.lookup_append_out 313344598566672463

MojoGrimoire.Soundness.lookup_cons_ne 13054486525892687080

MojoGrimoire.Soundness.ScalarCell.overwrite 15335873105930648681

MojoGrimoire.Soundness.BorrowCell 4733207613681898771

MojoGrimoire.Soundness.BorrowCell.free 16728970142714017013
```
