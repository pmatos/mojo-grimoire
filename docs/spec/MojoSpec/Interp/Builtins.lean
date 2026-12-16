import VersoManual
import MojoGrimoire.Interp.Builtins
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The standard library's builtins" =>

:::moduleDocs
:::

The value that a call of one of the standard library's builtins gives, and
what a `print` statement does. The builtins include `len` of a list or
of an `Int`, `range`, `iter`, `next` and `print`,
which writes its arguments' line and gives `None`.

:::readable MojoGrimoire.Interp.lenOf MojoGrimoire.Interp.printResult MojoGrimoire.Interp.printStmt
*Definition: the value of a builtin.* `len` gives the number of elements of a list, and `1` of an `Int`. A call of `print` that gives a value writes its arguments' line, then destroys and drops what the call's surroundings say, and gives `None`; as a statement it writes the line and keeps the variables.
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
MojoGrimoire.Interp.advanceRange 3164415190948506833

MojoGrimoire.Interp.errorMessage 14442120575947527146

MojoGrimoire.Interp.caughtError 12084278747075696745

MojoGrimoire.Interp.lenOf 4019621883720298642

MojoGrimoire.Interp.printResult 11175481962587219897

MojoGrimoire.Interp.printStmt 679369075834162172

MojoGrimoire.Interp.builtinResult 10390184347320928728
```
