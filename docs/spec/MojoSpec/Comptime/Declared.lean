import VersoManual
import MojoGrimoire.Comptime.Declared
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Statements for all values of the parameters: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.widen MojoGrimoire.Comptime.withFacts MojoGrimoire.Comptime.conditionClaim
*Rule: claims in branches.* In the branch that `comptime if c` chooses, `c`
is known to hold, and in the other its opposite. After `comptime assert c`, `c`
is known. Where `conforms_to(T, K)` is known, `T` has what `K` promises.
:::

:::readable MojoGrimoire.Comptime.errorStmt MojoGrimoire.Comptime.withRepeats MojoGrimoire.Comptime.repeatedConstants MojoGrimoire.Comptime.inOtherFile MojoGrimoire.Comptime.visitedType MojoGrimoire.Comptime.declaredStep MojoGrimoire.Comptime.declaredBlock
*Rule: compile-time statements in a declaration.* A body is checked once, for
all values of its parameters. Both branches of a `comptime if` must be valid,
unless its condition is known, and each may be the one that runs. A
`comptime for` may run any number of rounds, and the variable of the loop has an
unknown value. A `comptime assert` whose condition is known to be false ends the
path. A constant that a body declares is checked where it is first used, and
one that nothing uses after the bodies. In a file that
the main one imports an unused one is not checked. Two constants of one name in
one block are `duplicate`, and so is a constant of the file with the name of
another declaration beside it.
:::

```pins

MojoGrimoire.Comptime.widen 8705453441604879001

MojoGrimoire.Comptime.withFacts 16323363837926962858

MojoGrimoire.Comptime.conditionClaim 428247077656817201

MojoGrimoire.Comptime.errorStmt 1357262150539369039

MojoGrimoire.Comptime.visitedType 14615814120556870511

MojoGrimoire.Comptime.declaredStep 10815310074743757387

MojoGrimoire.Comptime.declaredBlock 3236336531403964958

MojoGrimoire.Comptime.inOtherFile 16877179063336724805

MojoGrimoire.Comptime.withRepeats 11382389902052497210

MojoGrimoire.Comptime.repeatedConstants 12029782801886473204
```
