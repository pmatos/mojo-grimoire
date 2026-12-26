import VersoManual
import MojoGrimoire.Elab.RaisedResults
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Where the result of a call that may raise is built" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.inLine MojoGrimoire.Elab.inLineArgs MojoGrimoire.Elab.livesInLine
*Definition: a variable that lives in one line.* A variable lives in one line when something after its
declaration, in the same block, names or assigns it other than in a branch, in a loop, on the right
side of an `and` or an `or`, or in one of two values that a condition chooses from. A condition that chooses between two
places, as in `x if c else z`, names both. How it is used, and what
else names it, does not matter.
:::

:::readable MojoGrimoire.Elab.raisesValue MojoGrimoire.Elab.declaredRaised MojoGrimoire.Elab.lateRaised
*Rule: the result of a call that may raise.* `var y = f()`, where $`f` may raise, builds the
value of $`f()` in $`y` when $`y` lives in one line. Otherwise the value is built elsewhere and
moves into $`y`, and dies there when nothing names $`y` at all. The first value of a variable that was declared with none
follows the same rule. A value that replaces another one always moves in.
:::

:::readable MojoGrimoire.Elab.stripExpr_declaredRaised MojoGrimoire.Elab.stripBlock_lateRaised
*Theorem: only drops change.* Erasing the drops leaves the same block, wherever the value is
built.
:::

```pins

MojoGrimoire.Elab.inLine 7419782085385971168

MojoGrimoire.Elab.inLineArgs 6426590702417780022

MojoGrimoire.Elab.livesInLine 2324998464343817408

MojoGrimoire.Elab.raisesValue 8924037549409197914

MojoGrimoire.Elab.declaredRaised 13549504003124379213

MojoGrimoire.Elab.lateRaised 10873310540770670801

MojoGrimoire.Elab.stripExpr_declaredRaised 15147268970728053494

MojoGrimoire.Elab.stripBlock_lateRaised 1969641888775408630
```
