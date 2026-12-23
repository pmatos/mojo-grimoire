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

:::readable MojoGrimoire.Interp.lenOf MojoGrimoire.Interp.writingResult MojoGrimoire.Interp.outputNumber MojoGrimoire.Interp.printLine MojoGrimoire.Interp.printStmt (pin := MojoGrimoire.Interp.rangeLength)
*Definition: the value of a builtin.* `len` gives the number of elements
of a list or array, the remaining length of a range and `1` for a number.
The String constructor joins its arguments' text with no separator,
giving the empty String for no arguments. A call of `print` writes
their text separated by spaces and ends the line. It gives `None`.
Both calls read the values before releasing their temporaries. As a
statement `print` writes the line and keeps the variables. A `print` that names
an output of the program writes there. `w.write(…)`
on a String `w` locates `w`, then appends its arguments' text, with no
separator, and gives `None`.
The length of a view is that of the elements that it shows.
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

:::readable MojoGrimoire.Interp.numInPlaceResult
*An in-place operator of a number.* The in-place operators of a number, such
as `__iadd__` (`MojoGrimoire.Check.numInPlace`), read their two arguments, the first passed
`mut`, store the result of the operator into the first, then finish the
call: a temporary that the first argument is, such as the result of a
getter, is stored back then.
:::

:::readable MojoGrimoire.Interp.hashIntoResult MojoGrimoire.Interp.readingResult
*The operations on a hasher and on a table.* Each reads its arguments before it releases
the values last used there. The one that takes a value into a hasher then
changes the hasher in its place.
:::

:::readable MojoGrimoire.Interp.inputCallResult
*The operations on the surroundings.* Each reads its arguments and does its
work before it releases the values last used there.
:::

:::readable MojoGrimoire.Interp.caughtError MojoGrimoire.Interp.errorMessage
*Error messages.* `Error()` carries the empty message.
`Error("item ", 3)` joins the text of its arguments in order without
inserting a separator, giving `item 3`. A handler keeps its error even
when it binds no name. A nested handler has its own current error, and
leaving it restores the surrounding one.
:::

```pins
MojoGrimoire.Interp.advanceRange 3441793750697807845

MojoGrimoire.Interp.errorMessage 5666844526453403521

MojoGrimoire.Interp.caughtError 4001372996984123526

MojoGrimoire.Interp.lenOf 535338610497926250

MojoGrimoire.Interp.rangeLength 11009251324769393631

MojoGrimoire.Interp.writingResult 3422507097810377477

MojoGrimoire.Interp.printStmt 3910050158553427265

MojoGrimoire.Interp.builtinResult 11623414115374600489

MojoGrimoire.Interp.numInPlaceResult 12645941085430185839

MojoGrimoire.Interp.hashIntoResult 2416932260659689415

MojoGrimoire.Interp.readingResult 2503194443928757822

MojoGrimoire.Interp.outputNumber 10318675294920926459

MojoGrimoire.Interp.printLine 1524503029694070141

MojoGrimoire.Interp.inputCallResult 8621032295326794209
```
