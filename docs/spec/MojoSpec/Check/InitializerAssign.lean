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

On acceptance, the assignment retains whatever property that validation established. It updates the receiver’s uninitialized, moved, held and touched parts and its pieces for the destination path. Its name, type and access stay the same. Only the receiver's record and the record of changes can differ afterwards.
:::

:::readable MojoGrimoire.Check.checkAssign_initializerVar
The same value rules apply to a whole variable that is not a local reference alias. On a reachable assignment, the lifetime of the old value must be allowed to end at the root. The resulting record describes the entire destination. This applies both to a mutable parameter and to the receiver replaced by a return.
:::

```pins
MojoGrimoire.Check.checkExpr_asValue 11079393291778283570

MojoGrimoire.Check.unindexedAssignment 12366430847128948000

MojoGrimoire.Check.checkSimple_initializerField 13650436449531568403

MojoGrimoire.Check.checkAssign_initializerVar 16698980189959285284
```
