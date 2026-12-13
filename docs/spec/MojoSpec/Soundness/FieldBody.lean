import VersoManual
import MojoGrimoire.Soundness.FieldBody
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Assignment through borrowed parameters" =>

:::moduleDocs
:::

Consider `p.left.a = p.right.b` followed by `bump(p.left.a, p.left.b)`. The assignment reads the second field of the right pair and writes the first field of the left pair. The call can then borrow both fields of the left pair for writing.

:::readable MojoGrimoire.Soundness.fieldRecordsWeaker MojoGrimoire.Soundness.FieldSource.weaken
Writing a field of an initialized variable leaves the variable initialized. The same names still lead to the same declared field types, even when the record of touched fields changes.
:::

:::readable MojoGrimoire.Soundness.checkedFieldAssignment
For a complete struct in a valid program without destructors, acceptance of a direct field assignment establishes permission to write below the starting parameter. The right-hand side must validate as an ordinary expression without contextual list typing, preserve the variable records during validation and yield a whole value of the field type on success. Its execution may already have changed the destination. Both the expression and the final write must respect the same permissions on struct cells.
:::

:::readable MojoGrimoire.Soundness.EvalContext.borrowed MojoGrimoire.Soundness.checkedTypedFieldAssignment
For a scalar assignment such as `p.left.a = -p.right.b`, the expression rules supply the required value. The right-hand side must validate at its reported type in the live flow phase. Its calls must respect the permission set of the body up to the available fuel. Evaluation at each smaller fuel and the final write then respect that same set.
:::

:::readable MojoGrimoire.Soundness.FieldSource.scalarRead MojoGrimoire.Soundness.checkedFieldCopy
Reading a scalar through a borrowed variable or a field yields a value of its declared type and changes no cell. An accepted assignment from such a place to a field copies a scalar of the required type, even if both places name parts of one cell.
:::

:::readable MojoGrimoire.Soundness.checkedScalarParam
Assigning a mutable scalar parameter with its entry record uses its binding as the destination. The same value rules apply. When the parameter names a field, its full path is permitted. When it names a scalar cell, the cell retains its type. In either case the parameter keeps its binding and the assignment restores its entry record.
:::

```pins
MojoGrimoire.Soundness.fieldRecordsWeaker 8928080828936588423

MojoGrimoire.Soundness.FieldSource.weaken 17814605876386662388

MojoGrimoire.Soundness.checkedFieldAssignment 12125973662741952945

MojoGrimoire.Soundness.FieldSource.scalarRead 17467678062894780028

MojoGrimoire.Soundness.checkedFieldCopy 2709772016936382078

MojoGrimoire.Soundness.checkedScalarParam 8106551860905022969

MojoGrimoire.Soundness.EvalContext.borrowed 13679501503840078898

MojoGrimoire.Soundness.checkedTypedFieldAssignment 13851305434691575265
```
