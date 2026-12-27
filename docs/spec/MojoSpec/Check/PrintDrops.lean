import VersoManual
import MojoGrimoire.Check.PrintDrops
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The drops around a printed literal" =>

:::moduleDocs
:::

The destruction of values puts drops around a literal argument of `print`;
they are checked once the operation's operands are read, when the literal is
built and before `print` writes. Both the print statement and `print` used
as a value check them there, after their arguments and getter loads.

:::readable MojoGrimoire.Check.checkPrintLiteralDrops
`checkPrintLiteralDrops` checks, for a wrapped literal argument of `print`, the call's pre-drops and the destruction of the places that die once the operation's operands are read; it does nothing for any other expression.
:::

:::readable MojoGrimoire.Check.printGroups MojoGrimoire.Check.checkPrintMoves
After the arguments of `print` are evaluated, a nested literal is built
before the one containing it. Within each group, all elements are
read before their places move. Moving the same place twice in one
group violates argument exclusivity. A later group cannot read a
moved place, including through a reference. The places printed directly
must still be readable.

With `x: List[Int] = [1]`, `print([x^, [], [x[0]]])` prints
`[[1], [], [1]]`. In `print([x^, []], x[0] + 1)` the sum has already
been computed, so the second argument prints `2`. Passing `x[0]`
directly gives `uninitializedUse`.
:::

:::readable MojoGrimoire.Check.finishPrint
*Rule: the end of a `print`.* Once its arguments are evaluated, the places
among them are read. Then its literals are built and the getters of the
subscripts read late are called, in argument order. The places that die
with a literal are destroyed once it is built. The references that
those getters invalidate are checked in these steps (`settleSteps`). What the getters move, they
move then; where a value dies with one of them, only after the other places are read.
:::

```pins
MojoGrimoire.Check.finishPrint 11554550925035764735

MojoGrimoire.Check.printGroups 7292404904933922884

MojoGrimoire.Check.checkPrintMoves 2485463682194432882

MojoGrimoire.Check.checkPrintLiteralDrops 1223480170820989589
```
