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

:::readable MojoGrimoire.Parse.declaredView? MojoGrimoire.Parse.BodyScope.lowerStmt MojoGrimoire.Parse.storedAs? MojoGrimoire.Parse.BodyScope.inferMade MojoGrimoire.Parse.BodyScope.inferSimple MojoGrimoire.Parse.Stmt.splits MojoGrimoire.Parse.TyEnv.storesNumber
*Rule: the statement of a conditional.* Any other statement makes the values
of its conditionals in hidden variables and then runs. `ref r = a if c else b`
binds a value that lives as long as `r`, unless the conditional is a
reference. A conditional that is assigned has the type of what reading the place
gives, `s[i]` with a getter too. An assignment to a place that an arm reads makes the value first.
A comprehension that is the whole value fills the place itself (see a comprehension
given to a place).
`var a: Span[T, origin_of(xs[0])] = e` makes the value of that type first, which `e` must
fit, and `a` is then a view of it as any other.
In `p op= a if c else b`, the calls that find `p` run before the condition, and so
they do in `p = e` when `e` needs statements and is not a conditional made in place. When `s[i, j]` is a
number, `s[i, j] += v` calls the getter once and then the setter once, and an index that
a getter gives is read again for each of them, as it is in `s[r[k].n] += v`. So it is for one index that is
converted: `s[1] += v` converts `1` for the getter, and once more for the setter, after the sum is made. A
store whose setter converts makes its value first too (see storing a
converted value), and so does a `raise` of a conditional with a literal of a list in an
arm. In `s[i, j] = v`, where `v` first takes the type that the getter
gives, the indices come before `v`. A store makes its value first too when it goes to a part of a subscript read late, which is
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
MojoGrimoire.Parse.BodyScope.inferMade 12224503258861990749

MojoGrimoire.Parse.BodyScope.madeInPlace? 14721977317092230945

MojoGrimoire.Parse.BodyScope.lowerStmt 560821852682908185

MojoGrimoire.Parse.BodyScope.inferSimple 5810587059358998125

MojoGrimoire.Parse.Stmt.splits 10921092897983057153

MojoGrimoire.Parse.BodyScope.lowerHead 6768929789072275431

MojoGrimoire.Parse.storedAs? 11325818640762875611

MojoGrimoire.Parse.BodyScope.lowerPattern 16657101942909724643

MojoGrimoire.Parse.BodyScope.elementsInTurn 3416649732857756931

MojoGrimoire.Parse.BodyScope.emitPlain 3846476454065973422

MojoGrimoire.Parse.TyEnv.storesNumber 12977652384533293388

MojoGrimoire.Parse.declaredView? 17227390957239487160
```
