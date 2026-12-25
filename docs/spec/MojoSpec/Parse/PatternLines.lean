import VersoManual
import MojoGrimoire.Parse.PatternLines
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Patterns that need compile-time code" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.beforeMember MojoGrimoire.Parse.typeSubjectLine MojoGrimoire.Parse.expectedMemberLine
*Definition: code of compile time without a word for it.* A `match` whose subject
is a type, and a member `.c` that is no case of an `enum`, no member of `DType`
and not called, are decided when the program is built. So a program with one of
them has compile-time code.
:::

```pins

MojoGrimoire.Parse.beforeMember 1022355834288457477

MojoGrimoire.Parse.typeSubjectLine 1170173929766208059

MojoGrimoire.Parse.expectedMemberLine 3308479708887487460
```
