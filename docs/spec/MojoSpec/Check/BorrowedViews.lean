import VersoManual
import MojoGrimoire.Check.BorrowedViews
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Views among the operands of an operation" =>

:::moduleDocs
:::

`print`, `String(...)` and the methods that write take their operands by
reference, as a call takes its arguments.

:::readable MojoGrimoire.Check.fromReading MojoGrimoire.Check.borrowedLoc MojoGrimoire.Check.checkViewAccess
*Rule: views among the operands of an operation.* An operand that is
a view that can change its elements is an access that changes them, also
when the operation only reads. When an operation has a view among its
operands, no operand may change what another one reads. So
`print(xs[0:1], xs[1:2])` is not valid for a list `xs` that may change, and neither is
`String(v, v[0])` for a view `v` of it. A view taken from one that says `mut=False`
only reads. A value in the braces of a t-string is written in its turn, so
it is no operand here.
:::

```pins
MojoGrimoire.Check.fromReading 9520312110127751172

MojoGrimoire.Check.borrowedLoc 15392721886775888891

MojoGrimoire.Check.checkViewAccess 13807087615523267755
```
