import VersoManual
import MojoGrimoire.Comptime.Statement
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Statements of compile-time code: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.neverTaken
*Definition: a path beside the one that runs.* The other branches stand as one
branch with a condition that is false and not known to be. It uses the values
that they read. The body of a `comptime for` may run no more, so what it reads
is used after each round.
:::

:::readable MojoGrimoire.Comptime.nestedStep MojoGrimoire.Comptime.keeping MojoGrimoire.Comptime.errorFirst MojoGrimoire.Comptime.stmtStep
*Definition: reading a statement.* A constant in a block leaves no code.
`comptime assert c, m` leaves none either, and its condition must hold in every
instance that is reached, or it is `violatedConstraint`. A constant is not a place: it is `immutablePlace` to
assign to it, also with an operator such as `+=`. A constant that is discarded, `_ = N`, is not made, and neither is the value of a known call that has none. A branch of an
`if` whose condition is known is not reached. A tuple pattern of compile-time code is `invalidPattern`
for a constant that is no tuple of its length. A variable of a literal type is
a name for the literal: assigning it any other value is `typeMismatch`. A variable whose
type is written as that of a function is a name for the function in the same way. A type
alone does nothing as a statement, and printing one is `notPrintable`. In a branch
that never runs a list is printed whatever its elements are. A `def` in a block
declares a plain function or makes a closure, and the error of an unknown decorator on it comes after its body. An `abi("C")` function that captures
is outside the subset. What the closures in a statement refer to lives to
the end of the statement. The name of a closure alone does nothing.
A variable whose type leaves parameters open has them from its first value.
The variable of a `comptime for` over indices has the type of that of any loop over them.
A handler takes its error, of the common type of the errors in the body before it, before
anything else in it.
:::

:::readable MojoGrimoire.Comptime.matchOfType?
*Definition: a `match` of a type.* It is a chain of `comptime if`, as a type has no value.
:::

```pins
MojoGrimoire.Comptime.neverTaken 5437128274259048070

MojoGrimoire.Comptime.stmtStep 13915803933088699967

MojoGrimoire.Comptime.nestedStep 14409176456743469353

MojoGrimoire.Comptime.keeping 10203168794917920879

MojoGrimoire.Comptime.errorFirst 9840702635363010128

MojoGrimoire.Comptime.matchOfType? 5953735553616755830
```
