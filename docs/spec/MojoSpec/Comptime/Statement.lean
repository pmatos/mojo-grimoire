import VersoManual
import MojoGrimoire.Comptime.Statement
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Statements of compile-time code: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.truth MojoGrimoire.Comptime.Arm MojoGrimoire.Comptime.armsOf MojoGrimoire.Comptime.chooseArm
*Rule: `comptime if`.* The branch whose condition holds is the one that runs,
and the others leave no code. Errors that only values tell are not errors of a
branch that is not chosen.
:::

:::readable MojoGrimoire.Comptime.othersOf MojoGrimoire.Comptime.Scope.partly MojoGrimoire.Comptime.partPlaces MojoGrimoire.Comptime.Scope.variables MojoGrimoire.Comptime.raises MojoGrimoire.Comptime.someValue
*Rule: values that another branch needs.* Unless its condition is known in
every instance, a `comptime if` is an `if` for the death of values. A variable
that only another branch reads dies where the chosen one begins, and so does a
value that the chosen branch replaces and another one leaves for what follows.
A value that every branch replaces dies after its last use before the
`comptime if`. When the chosen branch does not go on, what follows the
`comptime if` is read by the others.

This holds for each field on its own in a variable that may be without some of
its fields: the result of an initializer, a variable declared without a value,
and one that a field was moved out of. So each branch of an initializer may set
the same field. An initializer that returns needs all the fields of its result.
:::

:::readable MojoGrimoire.Comptime.usesOf MojoGrimoire.Comptime.neverTaken MojoGrimoire.Comptime.Scope.inside
*Definition: a path beside the one that runs.* The other branches stand as one
branch with a condition that is false and not known to be. It uses the values
that they read. The body of a `comptime for` may run no more, so what it reads
is used after each round.
:::

:::readable MojoGrimoire.Comptime.visited MojoGrimoire.Comptime.roundsLoop
*Rule: `comptime for`.* The body runs once for each value of a `range`, a list
or an array known at compile time, with the variable of the loop as a constant.
`break` and `continue` work as in a loop of the running program, and the
variables declared in the body die at the end of each round.
:::

:::readable MojoGrimoire.Comptime.nestedStep MojoGrimoire.Comptime.keeping MojoGrimoire.Comptime.stmtStep
*Definition: reading a statement.* A constant in a block leaves no code.
`comptime assert c, m` leaves none either, and its condition must hold in every
instance that is reached, or it is `violatedConstraint`. A constant is not a place: it is `immutablePlace` to
assign to it. A constant that is discarded, `_ = N`, is not made. A branch of an
`if` whose condition is known is not reached. A `def` in a block declares a plain
function or makes a closure. What the closures in a statement refer to lives to
the end of the statement. The name of a closure alone does nothing.
:::

:::readable MojoGrimoire.Comptime.computeRest MojoGrimoire.Comptime.blockStep
*Rule: after the end of a path.* What follows a `return` or a `raise` is not
reached. When the `return` stands in the chosen branch of a `comptime if`, the
calls that follow are not reached, but each `comptime assert`, condition and
constant that follows is.
:::

```pins

MojoGrimoire.Comptime.truth 11726049586092721566

MojoGrimoire.Comptime.Arm 6307352101634534089

MojoGrimoire.Comptime.armsOf 12495596135554359949

MojoGrimoire.Comptime.chooseArm 9401049110678183650

MojoGrimoire.Comptime.othersOf 11116226522658610618

MojoGrimoire.Comptime.Scope.partly 13946864816519379507

MojoGrimoire.Comptime.partPlaces 12531494928138800113

MojoGrimoire.Comptime.Scope.variables 6925579432094107546

MojoGrimoire.Comptime.raises 10219438926750336224

MojoGrimoire.Comptime.someValue 8042425567722177449

MojoGrimoire.Comptime.usesOf 6389531954110426737

MojoGrimoire.Comptime.neverTaken 14810521772872667915

MojoGrimoire.Comptime.Scope.inside 17518682725612139689

MojoGrimoire.Comptime.visited 16031715382078746022

MojoGrimoire.Comptime.roundsLoop 16890469355223250528

MojoGrimoire.Comptime.Read 8005683075298439364

MojoGrimoire.Comptime.stmtStep 17378271261523317968

MojoGrimoire.Comptime.computeRest 11754200822462816717

MojoGrimoire.Comptime.blockStep 8780697426941010741

MojoGrimoire.Comptime.nestedStep 8849150365578306870

MojoGrimoire.Comptime.keeping 10203168794917920879
```
