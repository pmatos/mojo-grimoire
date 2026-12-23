import VersoManual
import MojoGrimoire.Comptime.Made
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "When a call makes its constants: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.MadeArg MojoGrimoire.Comptime.mayAct MojoGrimoire.Comptime.movesConstants MojoGrimoire.Comptime.makesConstant
*Definition: constants among arguments.* An argument that names a constant, or
that is `comptime (e)`, makes a value. `materialize[N]()` is a call like any
other, and so is a conditional expression.
:::

:::readable MojoGrimoire.Comptime.constantsLast MojoGrimoire.Comptime.onlyCallee MojoGrimoire.Comptime.onlyMethod MojoGrimoire.Comptime.receiverArg MojoGrimoire.Comptime.madeLast
*Rule: constants are made last.* A call evaluates its other arguments first,
from left to right, and makes the constants among its arguments just before it
runs, from left to right. The values that it holds die in the opposite order:
the constants first, the last one first, and then the others. `f(N, g(5))` runs
`g`, then `f`, then destroys the value of `N`, then that of `g(5)`. The operands
of an operator, the receiver of a method and the index of a subscript are
arguments too.
:::

```pins

MojoGrimoire.Comptime.MadeArg 10453310917051860268

MojoGrimoire.Comptime.mayAct 2717326071128157434

MojoGrimoire.Comptime.movesConstants 8269343512475015075

MojoGrimoire.Comptime.makesConstant 15209220351425027100

MojoGrimoire.Comptime.constantsLast 18074620053662624383

MojoGrimoire.Comptime.onlyCallee 12078890775877751607

MojoGrimoire.Comptime.onlyMethod 1507217059881899198

MojoGrimoire.Comptime.receiverArg 11710411077846345830

MojoGrimoire.Comptime.madeLast 1815928786875456697
```
