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
an array, a range or an `Int`, `range`, `iter`, `next`, `String` and `print`,
which writes its arguments' line and gives `None`.

:::readable MojoGrimoire.Interp.lenOf MojoGrimoire.Interp.writingResult MojoGrimoire.Interp.printStmt (pin := MojoGrimoire.Interp.rangeLength)
*Definition: the value of a builtin.* `len` gives the number of elements
of a list or array, the remaining length of a range and `1` for an `Int`.
The String constructor joins its arguments' text with no separator,
giving the empty String for no arguments. A call of `print` writes
their text separated by spaces and ends the line. It gives `None`.
Both calls read the values before releasing their temporaries. As a
statement `print` writes the line and keeps the variables. `w.write(…)`
on a String `w` locates `w`, then appends its arguments' text, with no
separator, and gives `None`.
:::

:::readable MojoGrimoire.Interp.builtinResult (pin := MojoGrimoire.Interp.advanceRange)
*Reading the arguments.* A String operation evaluates its receiver
and other arguments, then reads them together, and has the fuel left. A String append keeps
the destination available for mutation. The call `len` reads its argument before releasing
the values last used there. `range` reads all its arguments after
evaluating the last one, then gives a range value and releases those
arguments. A list construction builds every element, up to the fuel
available. A `for` loop saves the range as its cursor. Its test and
its next element both use that copy. The call `iter(r)` reads
the current range into an independent value. The call `next(r)`
takes an element from the place supplied by its argument, raising
`StopIteration` if no element remains.
:::

:::readable MojoGrimoire.Interp.intInPlaceResult
*An in-place operator of $`\mathsf{Int}`.* `__iadd__`, `__isub__` and
`__imul__` of $`\mathsf{Int}` read their two arguments, the first passed
`mut`, store the result of the operator into the first, then finish the
call: a temporary that the first argument is, such as the result of a
getter, is stored back then.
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

MojoGrimoire.Interp.caughtError 13977674190897014836

MojoGrimoire.Interp.lenOf 8174873477249386517

MojoGrimoire.Interp.rangeLength 1222275615731334814

MojoGrimoire.Interp.writingResult 6769232063689151941

MojoGrimoire.Interp.printStmt 3856514541802018189

MojoGrimoire.Interp.builtinResult 1628482497129939576

MojoGrimoire.Interp.intInPlaceResult 1148901494101618286
```
