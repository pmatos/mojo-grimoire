import VersoManual
import MojoGrimoire.Interp.Builtins
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The standard library's builtins" =>

:::moduleDocs
:::

The value that a call of one of the standard library's builtins gives, and
what a `print` statement does. The builtins include `len` of a list,
an array, a range or an `Int`, `range`, `iter`, `next` and `print`,
which writes its arguments' line and gives `None`.

:::readable MojoGrimoire.Interp.lenOf MojoGrimoire.Interp.printResult MojoGrimoire.Interp.printStmt (pin := MojoGrimoire.Interp.rangeLength)
*Definition: the value of a builtin.* `len` gives the number of elements
of a list or array, the remaining length of a range and `1` for an `Int`.
A call of `print` that gives a value writes its arguments' line, then
destroys and drops what the call's surroundings say, and gives `None`.
As a statement it writes the line and keeps the variables.
:::

:::readable MojoGrimoire.Interp.builtinResult (pin := MojoGrimoire.Interp.advanceRange)
*Reading a length or a range.* `len` reads its argument before releasing
the values last used there. `range` reads all its arguments after
evaluating the last one, then gives a range value and releases those
arguments. A list construction builds every element, up to the fuel
available. A `for` loop saves the range as its cursor. Its test and
its next element both use that copy. The call `iter(r)` reads
the current range into an independent value. The call `next(r)`
takes an element from the place supplied by its argument, raising
`StopIteration` if no element remains.
:::

:::readable MojoGrimoire.Interp.caughtError MojoGrimoire.Interp.errorMessage
*Error messages.* `Error()` carries the empty message.
`Error("item ", 3)` joins the text of its arguments in order without
inserting a separator, giving `item 3`. A handler keeps its error even
when it binds no name. A nested handler has its own current error, and
leaving it restores the surrounding one.
:::

```pins
MojoGrimoire.Interp.advanceRange 7705946447595254629

MojoGrimoire.Interp.errorMessage 7507571260533000092

MojoGrimoire.Interp.caughtError 5655721446864942252

MojoGrimoire.Interp.lenOf 2011479396372872881

MojoGrimoire.Interp.rangeLength 1222275615731334814

MojoGrimoire.Interp.printResult 16895818283000157240

MojoGrimoire.Interp.printStmt 17354501251715971301

MojoGrimoire.Interp.builtinResult 16139265193668903725
```
