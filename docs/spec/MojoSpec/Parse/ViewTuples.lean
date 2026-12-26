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

:::readable MojoGrimoire.Parse.TyEnv.countedPart
A view whose type names its origin is what the name stands for. Any other part is taken out of what holds it.
:::

:::readable MojoGrimoire.Parse.ownPart
*Definition: the variable of one element.* The elements of a tuple that is taken apart at once can have
variables of their own. A program cannot write their names.
:::

```pins

MojoGrimoire.Parse.sharedPart 873235410160193946

MojoGrimoire.Parse.TyEnv.sideBySide 13239800514063150061

MojoGrimoire.Parse.TyEnv.viewTupleLoop? 4304440788916802587

MojoGrimoire.Parse.ownPart 7026388376256169655

MojoGrimoire.Parse.TyEnv.libraryLoop 8115290617954383441


MojoGrimoire.Parse.TyEnv.countedPart 13370412565166467899
```
