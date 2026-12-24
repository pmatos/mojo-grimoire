import VersoManual
import MojoGrimoire.Parse.ConditionalStmts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Statements with conditional expressions" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.BodyScope.madeInPlace?
*Rule: a conditional made in place.* The value of a conditional that
initializes a variable, that is assigned to a place or that is returned is
made there, with no value in between: `var x = a if c else b` is
`var x: T` and then an `if` that assigns one of the arms to `x`. The value is
made apart and then converted or stored when its type is another than the
one expected, and when a setter writes the element assigned to.
:::

:::readable MojoGrimoire.Parse.BodyScope.lowerStmt MojoGrimoire.Parse.storedAs? MojoGrimoire.Parse.BodyScope.inferSimple MojoGrimoire.Parse.Stmt.splits
*Rule: the statement of a conditional.* Any other statement makes the values
of its conditionals in hidden variables and then runs. `ref r = a if c else b`
binds a value that lives as long as `r`, unless the conditional is a
reference. An assignment to a place that an arm reads makes the value first.
In `p op= a if c else b`, the calls that find `p` run before the condition, and so
they do in `p = e` when `e` needs statements and is not a conditional made in place. A
store whose setter converts makes its value first too (see storing a
converted value).
:::

:::readable MojoGrimoire.Parse.BodyScope.lowerHead
*Rule: a conditional in the head of a block.* A conditional in the condition
of an `if`, or in what a `for` visits, is evaluated once, before the
statement. One in the condition of a `while` is evaluated before each round.
:::

```pins

MojoGrimoire.Parse.BodyScope.madeInPlace? 14721977317092230945

MojoGrimoire.Parse.BodyScope.lowerStmt 5229419406254621907

MojoGrimoire.Parse.BodyScope.inferSimple 4087639145102156636

MojoGrimoire.Parse.Stmt.splits 11837214366944604311

MojoGrimoire.Parse.BodyScope.lowerHead 8122240639494026752

MojoGrimoire.Parse.storedAs? 11325818640762875611
```
