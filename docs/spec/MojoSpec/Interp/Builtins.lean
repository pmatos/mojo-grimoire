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
their text separated by spaces and ends the line. It gives `None`. The turn of a
thread ends before the line.
Both calls read the values before releasing their temporaries. As a
statement `print` writes the line and keeps the variables. A `print` that names
an output of the program writes there, and a `write` on such an output holds back no
part of its text. `w.write(…)`
on a writer `w` locates `w`, then writes its arguments to it (the section on
writers), and gives `None`. So do the other operations that write.
The length of a view is that of the elements that it shows, and the length of
`xs`, for a parameter `*xs`, is the number of arguments.
:::

:::readable MojoGrimoire.Interp.builtinResult (pin := MojoGrimoire.Interp.advanceRange)
*Reading the arguments.* A String operation evaluates its receiver
and other arguments, then reads them together, and has the fuel left. It writes
the structs among them with their own writers. A String append keeps
the destination available for mutation. The call `len` reads its argument before releasing
the values last used there. `range` reads all its arguments after
evaluating the last one, then gives a range value and releases those
arguments. A list construction builds every element, up to the fuel
available. A `for` loop saves the range as its cursor. Its test and
its next element both use that copy. The call `iter(r)` reads
the current range into an independent value. The call `next(r)`
takes an element from the place supplied by its argument, raising
`StopIteration` if no element remains. The functions that turn a text into bytes in
memory or back (`foreignTextResult`), and those that work on open libraries (`dynamicResult`), read their arguments together too. A number with bytes that nothing defines
has no text: a program that writes one is outside the subset.
:::

:::readable MojoGrimoire.Interp.atomicStep
*Rule: an atomic operation is one step.* The turn of a thread ends before each
operation on an atomic value. Then the operation runs to its end, so no other
thread sees half of it, and no result is lost. Each read gives the newest value,
whatever its ordering is. The ordering, and a fence, say what the thread hands
on to others or learns from them. That of a `compare_exchange` depends on whether it
exchanges the value.
:::

:::readable MojoGrimoire.Interp.numInPlaceResult
*An in-place operator of a number.* The in-place operators of a number, such
as `__iadd__` (`MojoGrimoire.Check.numInPlace`), read their two arguments, the first passed
`mut`, store the result of the operator into the first, then finish the
call: a temporary that the first argument is, such as the result of a
getter, is stored back then.
:::

:::readable MojoGrimoire.Interp.hashIntoResult MojoGrimoire.Interp.hashFinishResult MojoGrimoire.Interp.computedResult MojoGrimoire.Interp.readingResult MojoGrimoire.Interp.numberValue
*The operations on a hasher, on a table, on vectors and on the surroundings.*
Each reads its arguments, and does its work, before it releases
the values last used there. The one that takes a value into a hasher then
changes the hasher in its place. The hash that a hasher gives at the end is that of the
library, or what the `finish` of a hasher of the program returns. The call that ends the program ends it once
its argument is read, and releases nothing.
:::

:::readable MojoGrimoire.Interp.caughtError MojoGrimoire.Interp.currentError MojoGrimoire.Interp.errorMessage
*Error messages.* `Error()` carries the empty message.
`Error("item ", 3)` joins the text of its arguments in order without
inserting a separator, giving `item 3`. A handler keeps its error even
when it binds no name. A nested handler has its own current error, and
leaving it restores the surrounding one. The current error is a value with its
type, which the tests that choose a handler read.
:::

```pins
MojoGrimoire.Interp.advanceRange 3949150942939899021

MojoGrimoire.Interp.errorMessage 5666844526453403521

MojoGrimoire.Interp.caughtError 4001372996984123526

MojoGrimoire.Interp.lenOf 7479247561033327200

MojoGrimoire.Interp.rangeLength 1606646322485346938

MojoGrimoire.Interp.writingResult 3250074663283594161

MojoGrimoire.Interp.printStmt 2472303028986328234

MojoGrimoire.Interp.builtinResult 12247006449496251608

MojoGrimoire.Interp.numInPlaceResult 12645941085430185839

MojoGrimoire.Interp.hashIntoResult 6366497176941640386

MojoGrimoire.Interp.readingResult 8337430720738119578

MojoGrimoire.Interp.computedResult 1067385663069257696

MojoGrimoire.Interp.numberValue 3097071564593211194

MojoGrimoire.Interp.outputNumber 10318675294920926459

MojoGrimoire.Interp.printLine 7289505686592760274

MojoGrimoire.Interp.currentError 9821998872776261964

MojoGrimoire.Interp.atomicStep 12115193273506277119

MojoGrimoire.Interp.hashFinishResult 16967128640314615074
```
