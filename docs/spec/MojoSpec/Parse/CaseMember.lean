import VersoManual
import MojoGrimoire.Parse.CaseMember
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of the cases of a type" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.caseValues MojoGrimoire.Parse.caseMember
*Definition: cases.* `case c` declares a case of an `enum` and
`case c(T, U)` one of a `union`, with the types of the values that it holds.
Cases may share a line, with `;` between them. Each is recorded as the static
method that makes a value of it.
:::

```pins
MojoGrimoire.Parse.caseValues 16401800191345051269

MojoGrimoire.Parse.caseMember 11307935144754764428
```
