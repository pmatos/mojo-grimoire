import VersoManual
import MojoGrimoire.Parse.EitherValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "or on values: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.armOf MojoGrimoire.Parse.foundAgain MojoGrimoire.Parse.chainOperands MojoGrimoire.Parse.visitOperands MojoGrimoire.Parse.TyEnv.eitherValue MojoGrimoire.Parse.eitherDepth
*Rule: `or` and `and` on values.* When the operands of `a or b` are values of a struct, the
result is one of the two. The operation runs as the conditional `h if h else b`, where
`h` is `a`, made once, and `a and b` as `b if h else h`. So the operand that is the
result is given to a new place as an arm of a conditional is: a variable is
copied, or moved at its last use, and a value that a call makes moves once. The other operand
dies as soon as the test shows that it is not needed, or is never made. In

```
var r = make(1) or make(2)
```

`make(1)` is destroyed before `make(2)` runs when it tests false, and moves into `r`
otherwise. The left operand may also be an element whose index runs no call. An operand of type `T` beside an `Optional[T]` converts first, which moves it once more.
Where the result would be a copy of a variable whose type has no implicit copy, the program is rejected
with `implicitCopy`, once both operands are free of other errors. A chain of `Bool` values, such as
`a or b and c`, stays as it is, since no program sees a `Bool` move.
:::

:::readable MojoGrimoire.Parse.TyEnv.referredFirst MojoGrimoire.Parse.TyEnv.referredIn
*Rule: a left operand that is a reference.* When the first thing that a statement evaluates is such an operation and its left operand is a call
that returns a reference, the reference is taken once, for the test and for the result. The result is then a copy of
what it refers to.
:::

:::readable MojoGrimoire.Parse.Expr.joins MojoGrimoire.Parse.heldDecls MojoGrimoire.Parse.TyEnv.eitherIn MojoGrimoire.Parse.TyEnv.eitherInStmt
*Definition: the operations of a statement.* Each `or` and `and` in the expressions of a
statement, or in the head of a block, is replaced in this way before the
conditionals of the statement are run. What holds a left operand is a hidden variable of the
statement.
:::

```pins
MojoGrimoire.Parse.TyEnv.referredFirst 12474737881897735646

MojoGrimoire.Parse.TyEnv.referredIn 7618729303619353490


MojoGrimoire.Parse.armOf 12666944486300409310

MojoGrimoire.Parse.foundAgain 16516962135028420088

MojoGrimoire.Parse.TyEnv.eitherValue 4594170335730211951

MojoGrimoire.Parse.eitherDepth 9981616429691056025

MojoGrimoire.Parse.Expr.joins 1773909774890896409

MojoGrimoire.Parse.heldDecls 16692659960723032905

MojoGrimoire.Parse.TyEnv.eitherIn 8681286639123896522

MojoGrimoire.Parse.TyEnv.eitherInStmt 15537348754934596079

MojoGrimoire.Parse.chainOperands 11458855262717122724

MojoGrimoire.Parse.visitOperands 9839228334132531232
```
