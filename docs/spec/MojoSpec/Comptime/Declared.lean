import VersoManual
import MojoGrimoire.Comptime.Declared
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Statements for all values of the parameters: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.inOtherFile MojoGrimoire.Comptime.visitedType MojoGrimoire.Comptime.declaredStep MojoGrimoire.Comptime.declaredBlock
*Rule: compile-time statements in a declaration.* A body is checked once, for
all values of its parameters. Both branches of a `comptime if` must be valid,
unless its condition is known, and each may be the one that runs. A
`comptime for` may run any number of rounds, and the variable of the loop has an
unknown value. A `comptime assert` whose condition is known to be false ends the
path. A constant that a body declares is checked where it stands. In a file that
the main one imports it is checked only where something uses it.
:::

```pins

MojoGrimoire.Comptime.widen 13119092300795149524

MojoGrimoire.Comptime.withFacts 16323363837926962858

MojoGrimoire.Comptime.conditionClaim 1870864407755693301

MojoGrimoire.Comptime.errorStmt 1357262150539369039


MojoGrimoire.Comptime.visitedType 14615814120556870511

MojoGrimoire.Comptime.declaredStep 6902766704232818722

MojoGrimoire.Comptime.declaredBlock 17895262583804425303

MojoGrimoire.Comptime.inOtherFile 16877179063336724805
```
