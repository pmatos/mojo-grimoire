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

:::readable MojoGrimoire.Comptime.errorStmt MojoGrimoire.Comptime.inOtherFile MojoGrimoire.Comptime.visitedType MojoGrimoire.Comptime.declaredStep MojoGrimoire.Comptime.declaredBlock
*Rule: compile-time statements in a declaration.* A body is checked once, for
all values of its parameters. Both branches of a `comptime if` must be valid,
unless its condition is known, and each may be the one that runs. A
`comptime for` may run any number of rounds, and the variable of the loop has an
unknown value. A `comptime assert` whose condition is known to be false ends the
path. A constant that a body declares is checked where it stands. In a file that
the main one imports it is checked only where something uses it.
:::

```pins

MojoGrimoire.Comptime.widen 9197617794119825782

MojoGrimoire.Comptime.withFacts 10297001986633744579

MojoGrimoire.Comptime.conditionClaim 16639930297209530903

MojoGrimoire.Comptime.errorStmt 2702288614904232757

MojoGrimoire.Comptime.visitedType 11158392058973624739

MojoGrimoire.Comptime.declaredStep 10946629294847110549

MojoGrimoire.Comptime.declaredBlock 3897283329247739697

MojoGrimoire.Comptime.inOtherFile 12190372671211949119
```
