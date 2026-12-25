import VersoManual
import MojoGrimoire.Comptime.Clauses
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The clauses of a comprehension: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.clauseStep
*Rule: comprehensions.* A name that a comprehension binds hides a constant or a
parameter of the same name within it. A comprehension in compile-time code is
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
MojoGrimoire.Comptime.readEnd 587957664069270585

MojoGrimoire.Comptime.readKey 3711113668170190945

MojoGrimoire.Comptime.writesLiteral 17523325808696227664

MojoGrimoire.Comptime.clauseStep 2373294384964472691
```
