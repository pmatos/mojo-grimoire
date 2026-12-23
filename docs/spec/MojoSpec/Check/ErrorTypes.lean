import VersoManual
import MojoGrimoire.Check.ErrorTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The type of a function's errors" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.raisedTy MojoGrimoire.Check.errorKind MojoGrimoire.Check.invalidError? MojoGrimoire.Check.stopName MojoGrimoire.Check.stopTy
*Definition: the type of a function's errors.* It is the type after `raises`, and
the library's `Error` when none is written, even in a program with a struct of
that name. It must be a type that a variable may have, and neither a trait nor a
type that a variable hides. An iterator that has nothing left raises
`StopIteration`, a struct with no fields that prints as its name. In a program that
does not name this type, the error of `next(r)` is only ever an `Error` with the text
`StopIteration`, which no such program can tell from it.
:::

```pins
MojoGrimoire.Check.raisedTy 17743267036078726049

MojoGrimoire.Check.errorKind 12342214736735116782

MojoGrimoire.Check.invalidError? 7801281376547154650

MojoGrimoire.Check.stopName 5881472164398743730

MojoGrimoire.Check.stopTy 18372560265248619258
```
