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

```pins
MojoGrimoire.Check.printGroups 16618712643850603372

MojoGrimoire.Check.checkPrintMoves 14958817580556187735

MojoGrimoire.Check.checkPrintLiteralDrops 15033982083080897831
```
