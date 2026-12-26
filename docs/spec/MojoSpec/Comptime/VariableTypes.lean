import VersoManual
import MojoGrimoire.Comptime.VariableTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Variables where a type stands: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.writtenExpression? MojoGrimoire.Comptime.variableIn? MojoGrimoire.Comptime.needsVariable MojoGrimoire.Comptime.checkVariables
*Rule: a variable has no type to give.* The type of a variable, an argument, a
result or a field is found before the program runs, so an expression with a variable
can't stand there. After `x: Int`, the parameter `y: x + 1` is `valueAsType`, and so
is `y: x`. A member that the type of `x` has as a type is one all the same: with
`comptime E = Int` in the struct of `x`, the parameter `y: x.E` holds an `Int`.
:::

:::readable MojoGrimoire.Comptime.firstComputed MojoGrimoire.Comptime.rejectVariable
*Rule: its own error comes first.* The expression is checked as it would be anywhere
else. With `x: List[Int]`, the type `x[Int]` is `noMatchingMethod`, and
`x.nosuch` is `unknownAttribute`. Of `x[0].k` only `x[0]` is looked at: that value
already depends on the running program, so the type is `valueAsType`, whether or
not there is a member `k`.
:::

```pins
MojoGrimoire.Comptime.writtenExpression? 4584673815444171027

MojoGrimoire.Comptime.variableIn? 2043975563933494736

MojoGrimoire.Comptime.needsVariable 8824154953938686359

MojoGrimoire.Comptime.checkVariables 17239443474352801532

MojoGrimoire.Comptime.firstComputed 11907223451697675338

MojoGrimoire.Comptime.rejectVariable 3759182162149423751
```
