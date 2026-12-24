import VersoManual
import MojoGrimoire.Parse.CaseMethods
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Comparing and writing the values of an enum and a union: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.caseEquality MojoGrimoire.Parse.caseInequality MojoGrimoire.Parse.withCaseEquality
*Rule: comparing values with cases.* Two values are equal when they have the
same case and what it holds is equal, compared from left to right until two
differ. Any `enum` can be compared, and a `union` when it says that it is
`Equatable`. A type that declares `__eq__` is compared by that. One with
parameters is compared for each set of its arguments, so `B[Int]` may have `==`
where `B[S]` has none.
:::

:::readable MojoGrimoire.Parse.caseWriter
*Rule: writing values with cases.* A type that says it is `Writable` and does
not declare `write_to` writes its name, with its arguments if it has
parameters, a dot and the case. A `union` then
writes what the case holds between parentheses, with `, ` between two values,
as in `U.pair(1, 2)`, and the parentheses also when it holds nothing.
:::

```pins

MojoGrimoire.Parse.caseEquality 1821969172484578198

MojoGrimoire.Parse.caseInequality 5830360387427226282

MojoGrimoire.Parse.withCaseEquality 16086507337513306665

MojoGrimoire.Parse.caseWriter 10074867382612982939
```
