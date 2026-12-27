import VersoManual
import MojoGrimoire.Elab.OperandMoves
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Moves and deaths among operands" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.placeMeets MojoGrimoire.Elab.exprMeets MojoGrimoire.Elab.exprsMeet MojoGrimoire.Elab.refsRead MojoGrimoire.Elab.copiedOnly MojoGrimoire.Elab.readFirst MojoGrimoire.Elab.movesTo MojoGrimoire.Elab.moveArg MojoGrimoire.Elab.movedArg MojoGrimoire.Elab.moveArgs MojoGrimoire.Elab.movedArgs
*Rule: moves into arguments.* An argument of a call, a method call, a
call of a function value or a list literal that is a variable or a field,
not an element or a reference, moves when the parameter that
takes it owns it, a `var` or a `deinit` parameter or an element of the
literal, it dies as the operation reads its operands, and it can move. A field
dies there only when it is assigned again before it is read: otherwise it dies
with its variable, and is copied. What moves no longer dies
there: the parameter has its value. When the operation takes the variable
several times, each destination but the last gets a copy, and the last one
the value: `f(x, x)` copies `x` once. An operation that also borrows the
variable, or reads a part of it once its operands are evaluated, copies it. So does one with an
operand that names a `ref` variable that may refer into the variable: after `ref r = x`,
`f(x, r)` copies `x` twice. In `f(r, x)` the copy of `r` is made by then, and `x` moves. A subscript read late
that a `ref` parameter takes is read before any copy (`readFirst`), so in `f(m[x], x)`
the variable `x` moves too.
:::

:::readable MojoGrimoire.Elab.readsBeside
*Rule: a field moves apart.* A field may move while the operation still reads
another part of its variable, a part that it borrows or copies later. The
field then moves into a temporary first, in the turn that its copy would have,
and once more into its parameter: `f(h.t, h.n)` moves `h.t` twice, `f(h.t, 3)`
once, and so does `f(h.u, h.t)` when both parameters are `var`, since the copy
of `h.u` is made by then. The elements of a list literal move in their turn
anyway. It moves apart as well beside an operand that is read through a
reference: with `ref r = y`, `f(x, r)` moves $`x` twice.
:::

:::readable MojoGrimoire.Elab.takesReceiver
*Rule: moves into a `var self`.* The receiver of a method whose `self` is a
`var` parameter moves as an argument before the others would: `x.f(3)`, the
last use of the variable `x`, gives its value to `self`, while `x.f(x)` gives
`self` a copy and the value to the argument. A field that dies there moves in
the same way, and moves apart when an argument reads another part of its
variable. A receiver that is an element is copied. The whole value of a call, `mk(1).f(3)`, is held in a
temporary that the receiver is the only use of, and moves into a `var` or
`deinit` `self` with no copy.
:::

:::readable MojoGrimoire.Elab.Deaths MojoGrimoire.Elab.Passing MojoGrimoire.Elab.Passing.deaths MojoGrimoire.Elab.Passing.settle MojoGrimoire.Elab.paramsInTurn MojoGrimoire.Elab.passing
*Rule: the deaths of an operation.* Of the variables that die once the
operands of an operation are read, those that move do not die there, and those
that a copy reads last die at that copy. The deaths keep their order: one
that belongs to a copy does not come before another that waits for all the
operands. The operands of a reflected operator are read from the right, so
none of its copies ends a variable, and so for any operands with turns. In the initializer that `@fieldwise_init`
gives, only the fields that a copy fills in turn do, and the others are read
together once every operand is evaluated.
:::

:::readable MojoGrimoire.Elab.moveOp MojoGrimoire.Elab.moveOps MojoGrimoire.Elab.movePlace MojoGrimoire.Elab.moveExpr MojoGrimoire.Elab.moveExprs
*Rule: moves in an expression.* Every operation of an expression moves its
arguments, and ends its variables, as the rules above say, the outer
operations first: a variable that dies in an operand of an operation dies
earlier when a copy of that operation is the last to read it. A call at the
root of a place moves its arguments too, whether it makes a value or returns a
reference (`movePlace`).
:::

:::readable MojoGrimoire.Elab.stripExpr_moveArg MojoGrimoire.Elab.stripExprs_moveArgs MojoGrimoire.Elab.stripExprs_settle MojoGrimoire.Elab.stripExpr_moveOp MojoGrimoire.Elab.stripExprs_moveOps MojoGrimoire.Elab.stripPlace_movePlace MojoGrimoire.Elab.stripExpr_moveExpr MojoGrimoire.Elab.stripExprs_moveExprs
*Theorem: moves add only drops.* Erasing the drops of an expression with its
moves gives what erasing those of the expression gives.
:::

```pins
MojoGrimoire.Elab.stripPlace_movePlace 203318416123900622

MojoGrimoire.Elab.movePlace 8288446884991343275

MojoGrimoire.Elab.copiedOnly 4042766547236266111

MojoGrimoire.Elab.movesTo 13290505652267389533

MojoGrimoire.Elab.moveArg 1374335314276971214

MojoGrimoire.Elab.movedArg 18015057105570347249

MojoGrimoire.Elab.moveArgs 1147933162700763720

MojoGrimoire.Elab.movedArgs 7894549130520125203

MojoGrimoire.Elab.Deaths 10812144182719452807

MojoGrimoire.Elab.Passing 10753855840304485478

MojoGrimoire.Elab.Passing.deaths 11652805081524459936

MojoGrimoire.Elab.Passing.settle 8144154195002402178

MojoGrimoire.Elab.paramsInTurn 13075427837390522147

MojoGrimoire.Elab.passing 10639796040485901523

MojoGrimoire.Elab.moveOp 7852340533083691540

MojoGrimoire.Elab.moveOps 3300850244875311578

MojoGrimoire.Elab.moveExpr 14750369231740954870

MojoGrimoire.Elab.moveExprs 8178381700173918108

MojoGrimoire.Elab.stripExpr_moveArg 6677230837454073751

MojoGrimoire.Elab.stripExprs_moveArgs 14922736661557954015

MojoGrimoire.Elab.stripExprs_settle 7806753451177650512

MojoGrimoire.Elab.stripExpr_moveOp 18400749105501791238

MojoGrimoire.Elab.stripExprs_moveOps 993535806346829434

MojoGrimoire.Elab.stripExpr_moveExpr 6829063915364837886

MojoGrimoire.Elab.stripExprs_moveExprs 17158287676302487833

MojoGrimoire.Elab.takesReceiver 4336082101135456186

MojoGrimoire.Elab.placeMeets 17996192156121790528

MojoGrimoire.Elab.exprMeets 1446073868796227224

MojoGrimoire.Elab.exprsMeet 6453128672087910613

MojoGrimoire.Elab.readsBeside 7775265891894649510

MojoGrimoire.Elab.refsRead 16081964080034738722

MojoGrimoire.Elab.readFirst 17462557211495600498
```
