import VersoManual
import MojoGrimoire.Parse.ViewTuples
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Loops over views side by side" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.sharedPart MojoGrimoire.Parse.TyEnv.sideBySide MojoGrimoire.Parse.TyEnv.viewTupleLoop? MojoGrimoire.Parse.TyEnv.libraryLoop
*Rule: `enumerate` and `zip` over views.* `for i, c in enumerate(s.codepoint_slices())` takes the
next view in each round and counts the rounds. `for a, b in zip(x, y)` takes the next part of
each, in the order of the text, and ends with the first that has none left. The names of
such a loop cannot be assigned, `immutablePlace`.
:::

:::readable MojoGrimoire.Parse.ownPart
*Definition: the variable of one element.* The elements of a tuple that is taken apart at once can have
variables of their own. A program cannot write their names.
:::

```pins

MojoGrimoire.Parse.sharedPart 873235410160193946

MojoGrimoire.Parse.TyEnv.sideBySide 6370994035272262135

MojoGrimoire.Parse.TyEnv.viewTupleLoop? 10255120608839551482

MojoGrimoire.Parse.ownPart 7026388376256169655

MojoGrimoire.Parse.TyEnv.libraryLoop 8115290617954383441

```
