import VersoManual
import MojoGrimoire.Check.InitializerAssign
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Assignment to a receiver field" =>

:::moduleDocs
:::

An initializer can build a receiver one field at a time. Writing a nested field such as `self.pair.left` can leave `self.pair.right` uninitialized.

:::readable MojoGrimoire.Check.checkExpr_asValue
An ordinary value expression uses value mode without a target. A getter in an assignment may also need the assignment target.
:::

:::readable MojoGrimoire.Check.unindexedAssignment
A destination with no subscripts requires no setter and no second validation of indices, even when it also occurs as the left operand of a binary expression on the right.
:::

:::readable MojoGrimoire.Check.checkSimple_initializerField
Suppose the destination is a writable field of a receiver under construction, reached directly without a subscript. Every locally bound reference has only whole variables as origins. The assigned expression is validated as an ordinary value, with no list literal requiring a contextual type or a length diagnostic for a list literal where `Int` is expected. Suppose that validating the value against the destination preserves the state apart from recorded changes.

On acceptance, the assignment retains whatever property that validation established. It updates the receiver's uninitialized parts for the destination path and keeps its name, type and access. Only the receiver's record and the record of changes can differ afterwards.
:::

```pins
MojoGrimoire.Check.checkExpr_asValue 11079393291778283570

MojoGrimoire.Check.unindexedAssignment 12366430847128948000

MojoGrimoire.Check.checkSimple_initializerField 13519842960066254757
```
