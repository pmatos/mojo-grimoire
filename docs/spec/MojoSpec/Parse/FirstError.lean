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

:::readable MojoGrimoire.Parse.foundBefore MojoGrimoire.Parse.typeError MojoGrimoire.Parse.firstError
*Rule: the first error of a file.* When a declaration has a syntax error, the
file up to the first of these is checked for its types. If it has an error of
types, this is the first error of the file, and otherwise the syntax error is.
An error in a method that comes after the syntax error counts only when
something before this error uses the method. Uses of values that are not
initialized or were moved, and a missing `return`, need the whole function, so
they come after every syntax error. When something before the syntax error is
outside the subset, the syntax error is the one reported.
:::

:::readable MojoGrimoire.Parse.readProgram
*Rule: errors at file scope.* An error of the characters or at file scope comes
before all errors of types and all errors of declarations.
:::

```pins
MojoGrimoire.Parse.foundBefore 11520207905600135060

MojoGrimoire.Parse.typeError 7637699383806215597

MojoGrimoire.Parse.firstError 1933370224806664932

MojoGrimoire.Parse.readProgram 15519222071534590657
```
