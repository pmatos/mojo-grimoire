import VersoManual
import MojoGrimoire.Check.ListElementWrite
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Writing an element of a list variable" =>

:::moduleDocs
:::

A valid destination `xs[i]` has a list at the receiver and an integer index. Validation records the change at the list element and keeps the receiver binding.

:::readable MojoGrimoire.Check.listAssignmentPath MojoGrimoire.Check.valueSubscript_varMissing MojoGrimoire.Check.checkSimple_listElemMissing
A list element uses an ordinary element destination. An assignment to an element of a receiver that is not in scope is rejected.
:::

:::readable MojoGrimoire.Check.shapeOf_listElement MojoGrimoire.Check.resolvePlace_local MojoGrimoire.Check.changePlace_known
The shape has one list-element step. With no reference binding at its root, the place is direct. When it invalidates no reference, marking the change retains the other facts in scope.
:::

:::readable MojoGrimoire.Check.rejectIntElem_list MojoGrimoire.Check.rejectSubscriptTarget_found MojoGrimoire.Check.rejectBinarySelf_list MojoGrimoire.Check.checkSimple_listElemPrefix
Integer-subscript rules do not apply to a list, even when the value reads the element itself as the left operand of an operator. A subscript of a variable in scope is no subscript of a prelude name. The index and the receiver are validated, and the destination must be writable before the assigned value is considered.
:::

```pins
MojoGrimoire.Check.listAssignmentPath 9502811769571501847

MojoGrimoire.Check.valueSubscript_varMissing 4538130480684679867

MojoGrimoire.Check.checkSimple_listElemMissing 12219580793310586149

MojoGrimoire.Check.shapeOf_listElement 5647628660251481103

MojoGrimoire.Check.resolvePlace_local 425974143555680696

MojoGrimoire.Check.changePlace_known 15342902294085022531

MojoGrimoire.Check.rejectIntElem_list 9417368782072273031

MojoGrimoire.Check.rejectSubscriptTarget_found 4341479316068231705

MojoGrimoire.Check.rejectBinarySelf_list 7035424685009270855

MojoGrimoire.Check.checkSimple_listElemPrefix 8108924729028726985
```
