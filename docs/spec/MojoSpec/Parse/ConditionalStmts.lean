import VersoManual
import MojoGrimoire.Parse.ConditionalStmts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Statements with conditional expressions" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.valueConditional? MojoGrimoire.Parse.BodyScope.madeInPlace? MojoGrimoire.Parse.storesDirectly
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
In `p op= a if c else b`, the calls that find `p` run before the condition. A
store whose setter converts makes its value first too (see storing a
converted value), and so does one to a part of a subscript read late, which is
then stored back (see changing a part of a subscript).
:::

:::readable MojoGrimoire.Parse.BodyScope.lowerPattern MojoGrimoire.Parse.BodyScope.elementsInTurn MojoGrimoire.Parse.BodyScope.emitPlain
*Rule: a pattern whose value is evaluated in steps.* When `a, b = e` runs
statements before `e` is made, the indices of `a` and `b` are still evaluated
before all of them. In the literal on the right of an assignment, a subscript
read late calls its getter in its turn, before the elements on its right run.
:::

:::readable MojoGrimoire.Parse.BodyScope.lowerHead
*Rule: a conditional in the head of a block.* A conditional in the condition
of an `if`, or in what a `for` visits, is evaluated once, before the
statement. One in the condition of a `while` is evaluated before each round.
:::

```pins

MojoGrimoire.Parse.valueConditional? 4661564389708029647

MojoGrimoire.Parse.BodyScope.madeInPlace? 7728411341857762920

MojoGrimoire.Parse.storesDirectly 2565414235657849039

MojoGrimoire.Parse.BodyScope.lowerStmt 14817757651628141575

MojoGrimoire.Parse.BodyScope.inferSimple 5280111710636973344

MojoGrimoire.Parse.Stmt.splits 14577067811598412094

MojoGrimoire.Parse.BodyScope.lowerHead 8122240639494026752

MojoGrimoire.Parse.storedAs? 11325818640762875611

MojoGrimoire.Parse.BodyScope.lowerPattern 17904784074915401835

MojoGrimoire.Parse.BodyScope.elementsInTurn 3416649732857756931

MojoGrimoire.Parse.BodyScope.emitPlain 3846476454065973422
```
