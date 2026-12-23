import VersoManual
import MojoGrimoire.Check.ErrorTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The type of a function's errors" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.raisedTy MojoGrimoire.Check.errorKind MojoGrimoire.Check.invalidError?
*Definition: the type of a function's errors.* It is the type after `raises`, and
the library's `Error` when none is written, even in a program with a struct of
that name. It must be a type that a variable may have, and neither a trait nor a
type that a variable hides.
:::

```pins
MojoGrimoire.Check.raisedTy 17743267036078726049

MojoGrimoire.Check.errorKind 12342214736735116782

MojoGrimoire.Check.invalidError? 7801281376547154650
```
