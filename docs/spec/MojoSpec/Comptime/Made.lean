import VersoManual
import MojoGrimoire.Comptime.Made
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "When a call makes its constants: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.MadeArg MojoGrimoire.Comptime.mayAct MojoGrimoire.Comptime.constantsPrecede MojoGrimoire.Comptime.movesConstants MojoGrimoire.Comptime.makesConstant
*Definition: constants among arguments.* An argument that names a constant, or
that is `comptime (e)`, makes a value. `materialize[N]()` is a call like any
other, and so is a conditional expression.
:::

:::readable MojoGrimoire.Comptime.constantsLast MojoGrimoire.Comptime.withOverloads MojoGrimoire.Comptime.chosenCallee MojoGrimoire.Comptime.callRuns MojoGrimoire.Comptime.methodRuns MojoGrimoire.Comptime.methodLast MojoGrimoire.Comptime.valueLast MojoGrimoire.Comptime.receiverArg MojoGrimoire.Comptime.madeLast
*Rule: constants are made last.* A call evaluates its other arguments first,
from left to right, converts them, and makes the constants among its arguments
and the default values that it uses just before it runs, in the order of the
parameters. The values that it holds die in the opposite order:
the constants first, the last one first, and then the others. `f(N, g(5))` runs
`g`, then `f`, then destroys the value of `N`, then that of `g(5)`. The operands
of an operator, the receiver of a method and the index of a subscript are
arguments too, and so are those of a call of a value: a closure, a function that a variable or a field holds, or a
value of a struct with `__call__`. The rule is the same for a static method, for a call through a trait, for a call with
parameters in brackets and for one that gives a reference. Which of several declarations of a name the call
runs is found first, from the types of the arguments. The constants among the arguments for `*xs` come before the others.
The two operands of an operator on a `SIMDLength` have no order that a program can see.
A constant before another argument of an initializer with both `*xs` and parameters
in brackets is outside this semantics.
:::

```pins
MojoGrimoire.Comptime.methodLast 11351353294556742262

MojoGrimoire.Comptime.valueLast 1961782734824185694

MojoGrimoire.Comptime.MadeArg 10453310917051860268

MojoGrimoire.Comptime.mayAct 2717326071128157434

MojoGrimoire.Comptime.constantsPrecede 11719383926289719810

MojoGrimoire.Comptime.movesConstants 8156081857110083077

MojoGrimoire.Comptime.makesConstant 15209220351425027100

MojoGrimoire.Comptime.constantsLast 3754394579176681596

MojoGrimoire.Comptime.receiverArg 11710411077846345830

MojoGrimoire.Comptime.madeLast 12677979943935617271

MojoGrimoire.Comptime.withOverloads 9135236926307807875

MojoGrimoire.Comptime.chosenCallee 14321055797787371435

MojoGrimoire.Comptime.callRuns 645343540238124206

MojoGrimoire.Comptime.methodRuns 10390980381613719058
```
