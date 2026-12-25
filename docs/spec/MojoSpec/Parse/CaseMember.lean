import VersoManual
import MojoGrimoire.Parse.CaseMember
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of the cases of a type" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.valueType? MojoGrimoire.Parse.caseValue MojoGrimoire.Parse.caseValues MojoGrimoire.Parse.caseMember
*Definition: cases.* `case c` declares a case of an `enum` and
`case c(T, U)` one of a `union`, with the types of the values that it holds.
Cases may share a line, with `;` between them. Each is recorded as the static
method that makes a value of it.

A value written with a name, a default, `var` or `ref`, or as an expression that is
no type, is read as part of the declaration, which is not valid then.
:::

```pins
MojoGrimoire.Parse.caseValues 4197454880088065627

MojoGrimoire.Parse.caseMember 7368218411233022195

MojoGrimoire.Parse.valueType? 13742981384022191901

MojoGrimoire.Parse.caseValue 12176215244800433377
```
