import VersoManual
import MojoGrimoire.Parse.FirstError
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.FirstError` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Which error comes first: readable blocks" =>

:::moduleDocs
:::

Syntax and types are checked together, statement by statement, so an error of
types can come before a syntax error.

:::readable MojoGrimoire.Parse.typeError MojoGrimoire.Parse.FirstSyntax.named MojoGrimoire.Parse.firstError MojoGrimoire.Parse.readTokens
*Rule: the first error of a file.* A syntax error counts as an unknown name at
its place, so the first error of a file is the first in the order in which
declarations are looked at. If this is one of these names, the error is its
syntax error. An error in a method that comes after a syntax error is therefore
reported only when something before that error uses the method. Uses of values
that are not initialized or were moved, and a missing `return`, need the whole
function, so they come after every syntax error. When something in the file is
outside the subset, such as a type or a function of the library used as a value,
the first syntax error in the order of the pieces is the one
reported.
:::

:::readable MojoGrimoire.Parse.readProgram
*Rule: errors at file scope.* An error of the characters or at file scope comes
before all errors of types and all errors of declarations.
:::

```pins
MojoGrimoire.Parse.readTokens 7332344293593157164

MojoGrimoire.Parse.FirstSyntax.named 17672681895055645894

MojoGrimoire.Parse.typeError 1946624983132879911

MojoGrimoire.Parse.firstError 17928017745608734564

MojoGrimoire.Parse.readProgram 7021918478644173496
```
