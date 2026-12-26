import VersoManual
import MojoGrimoire.Comptime.Clauses
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The clauses of a comprehension: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.linksHold? MojoGrimoire.Comptime.knownChain
*Rule: a chain of known comparisons.* `2 < N < 9` is known when each of its
comparisons is, in an `if` of the running program too.
:::

:::readable MojoGrimoire.Comptime.loopError? MojoGrimoire.Comptime.clauseStep
*Rule: comprehensions.* A name that a comprehension binds hides a constant or a
parameter of the same name within it. A constant that the running program cannot
have, such as a list, is `notMaterializable` where a loop or a comprehension goes
through it. The arguments for `*args: *Ts` as a whole cannot be gone through: `missingMethod`. A comprehension in compile-time code is
outside this semantics.
:::

:::readable MojoGrimoire.Comptime.readEnd MojoGrimoire.Comptime.readKey MojoGrimoire.Comptime.writesLiteral
*Rule: constants as keys.* A constant that is declared without a type, and
whose value is a literal, stands for that literal, which is no element of a set and
no key where nothing gives the comprehension a type: after `comptime N = 3`,
`{N for x in xs}` is `typeMismatch`. A constant declared with a type, a parameter, the
variable of a `comptime for` and what a call gives are values of their type, and
so is an operation on one of them: after `comptime N: Int = 3`, `{N + 1 for x in xs}` is a
`Set[Int]`.
:::

```pins
MojoGrimoire.Comptime.clauseStep 6659980065364136865

MojoGrimoire.Comptime.readEnd 587957664069270585

MojoGrimoire.Comptime.readKey 3711113668170190945

MojoGrimoire.Comptime.writesLiteral 17523325808696227664

MojoGrimoire.Comptime.linksHold? 4124149524925928979

MojoGrimoire.Comptime.knownChain 16064412275309101236

MojoGrimoire.Comptime.loopError? 15683533948088677687
```
