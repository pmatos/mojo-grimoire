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
and the others leave no code, but the handlers around them take their errors into account. Errors that only values tell are not errors of a
branch that is not chosen. A condition that is no `Bool` holds when `Bool(c)` is
`True`, so a text, a list or an optional value may stand there, and so may a value of
a struct with `__bool__`.
:::

:::readable MojoGrimoire.Comptime.neverTaken
*Definition: a path beside the one that runs.* The other branches stand as one
branch with a condition that is false and not known to be. It uses the values
that they read. The body of a `comptime for` may run no more, so what it reads
is used after each round.
:::

:::readable MojoGrimoire.Comptime.writtenPlace
*Definition: the target of an assignment.* `q[i] = e` writes with the setter alone, so a getter
with parameters in brackets is not called for it.
:::

:::readable MojoGrimoire.Comptime.nestedStep MojoGrimoire.Comptime.keeping MojoGrimoire.Comptime.errorFirst MojoGrimoire.Comptime.isText MojoGrimoire.Comptime.stmtStep
*Definition: reading a statement.* A constant in a block leaves no code.
`comptime assert c, m` leaves none either, and its condition must hold in every
instance that is reached, or it is `violatedConstraint`. A constant is not a place: it is `immutablePlace` to
assign to it, also with an operator such as `+=`. A constant that is discarded, `_ = N`, is not made. A branch of an
`if` whose condition is known is not reached. A tuple pattern of compile-time code is `invalidPattern`
for a constant that is no tuple of its length. A variable of a literal type is
a name for the literal: assigning it any other value is `typeMismatch`. A type
alone does nothing as a statement, and printing one is `notPrintable`. A
variable that holds the name of a type is a `StaticString`. A `def` in a block
declares a plain function or makes a closure. What the closures in a statement refer to lives to
the end of the statement. The name of a closure alone does nothing.
A variable whose type leaves parameters open has them from its first value.
A handler `except X:` may name a generic struct without its parameters, a type that no error
has. A handler takes its error, of the common type of the errors in the body before it, before
anything else in it.
:::

:::readable MojoGrimoire.Comptime.computeRest MojoGrimoire.Comptime.matchOfType? MojoGrimoire.Comptime.blockStep
*Rule: after the end of a path.* What follows a `return` or a `raise` is not
reached. When the `return` stands in the chosen branch of a `comptime if`, the
calls that follow are not reached, but each `comptime assert`, condition and
constant that follows is.
:::

```pins
MojoGrimoire.Comptime.truth 5523532096489120258

MojoGrimoire.Comptime.Arm 6307352101634534089

MojoGrimoire.Comptime.armsOf 12495596135554359949

MojoGrimoire.Comptime.chooseArm 5823231087280549358

MojoGrimoire.Comptime.neverTaken 14810521772872667915

MojoGrimoire.Comptime.stmtStep 10047540878208739118

MojoGrimoire.Comptime.computeRest 11754200822462816717

MojoGrimoire.Comptime.blockStep 1697883379458443448

MojoGrimoire.Comptime.isText 561085264433481777

MojoGrimoire.Comptime.nestedStep 4866789716257355204

MojoGrimoire.Comptime.keeping 10203168794917920879

MojoGrimoire.Comptime.writtenPlace 3991510772951599117

MojoGrimoire.Comptime.errorFirst 9840702635363010128

MojoGrimoire.Comptime.matchOfType? 5953735553616755830
```
