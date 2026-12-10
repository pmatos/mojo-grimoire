import VersoManual
import MojoGrimoire.Check.ListElementWrite
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Writing an element of a list variable" =>

:::moduleDocs (fingerprint := "13738956889271339874")
:::

A valid destination `xs[i]` has a list at the receiver and an integer index. Validation records the change at the list element and keeps the receiver binding.

:::readable MojoGrimoire.Check.listAssignmentPath MojoGrimoire.Check.valueSubscript_varMissing MojoGrimoire.Check.checkSimple_listElemMissing (fingerprint := "10877798127151151905")
A list element uses an ordinary element destination. An assignment to an element of a receiver that is not in scope is rejected.
:::

:::readable MojoGrimoire.Check.shapeOf_listElement MojoGrimoire.Check.resolvePlace_local MojoGrimoire.Check.changePlace_known (fingerprint := "9164039611428817376")
The shape has one list-element step. With no reference binding at its root, the place is direct. When it invalidates no reference, marking the change retains the other facts in scope.
:::

:::readable MojoGrimoire.Check.rejectIntElem_list MojoGrimoire.Check.rejectSubscriptTarget_found MojoGrimoire.Check.rejectBinarySelf_list MojoGrimoire.Check.checkSimple_listElemPrefix (fingerprint := "5650795812950658071")
Integer-subscript rules do not apply to a list, even when the value reads the element itself as the left operand of an operator. A subscript of a variable in scope is no subscript of a prelude name. The index and the receiver are validated, and the destination must be writable before the assigned value is considered.
:::
