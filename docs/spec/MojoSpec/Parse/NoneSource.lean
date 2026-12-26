import VersoManual
import MojoGrimoire.Parse.NoneSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The type `NoneType`: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.noneSource MojoGrimoire.Parse.noneDecl
*Definition: `NoneType`.* The type has one value, which is printed `None` and takes no memory. The
literal `None`, and the call of a function that has no result, convert to it. A value of
`NoneType` does not convert back, so a function without a result cannot return one
(`typeMismatch`). It can be copied, moved and written, and has no operators: `n == None`
and `n is None` are `missingMethod`. A function with the result `NoneType` must return
one on every path (`missingReturn`), for which a bare `return` is enough.
:::

```pins

MojoGrimoire.Parse.noneSource 3196942922066088444

MojoGrimoire.Parse.noneDecl 2338009840931620271
```
