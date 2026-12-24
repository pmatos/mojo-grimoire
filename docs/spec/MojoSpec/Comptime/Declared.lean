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

:::readable MojoGrimoire.Comptime.signatureFacts
*Rule: claims in a signature.* The types of a signature may need the claims
that the `where` after it makes: the result of
`def f[n: Int]() -> S[n] where n > 0` may be an `S[n]` that needs `n > 0`.
Those of a struct are known in the types of its fields and in the signatures
of its methods.
:::

```pins
MojoGrimoire.Comptime.widen 8705453441604879001

MojoGrimoire.Comptime.withFacts 16323363837926962858

MojoGrimoire.Comptime.conditionClaim 1870864407755693301

MojoGrimoire.Comptime.errorStmt 1357262150539369039

MojoGrimoire.Comptime.visitedType 14615814120556870511

MojoGrimoire.Comptime.declaredStep 6902766704232818722

MojoGrimoire.Comptime.declaredBlock 3236336531403964958

MojoGrimoire.Comptime.inOtherFile 16877179063336724805

MojoGrimoire.Comptime.signatureFacts 17738431650009342090
```
