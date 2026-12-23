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

MojoGrimoire.Comptime.MadeArg 12113219625438502719

MojoGrimoire.Comptime.mayAct 3732913482344342415

MojoGrimoire.Comptime.movesConstants 10259678736263937228

MojoGrimoire.Comptime.makesConstant 10831587855322488519

MojoGrimoire.Comptime.constantsLast 4206454372239195185

MojoGrimoire.Comptime.onlyCallee 15390979061935317654

MojoGrimoire.Comptime.onlyMethod 15978969259990024332

MojoGrimoire.Comptime.receiverArg 512292397849129504

MojoGrimoire.Comptime.madeLast 8568524442073808641
```
