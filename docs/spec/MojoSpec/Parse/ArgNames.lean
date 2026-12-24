import VersoManual
import MojoGrimoire.Parse.ArgNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.ArgNames` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The syntax of arguments given by keyword: readable blocks" =>

:::moduleDocs
:::

An argument of a call may start with the name of a parameter and `=`.

:::readable MojoGrimoire.Parse.argName
*Rule: the name of an argument.* The name is an identifier that is not a
keyword of the language. It is a syntax error to give one name twice in a call,
or to write a positional argument after one given by keyword.
:::

:::readable MojoGrimoire.Parse.atIndexName
*Rule: an index by keyword.* Between brackets, a name and `=` start an index given
by keyword, and a positional one may follow it.
:::

```pins

MojoGrimoire.Parse.argName 14984251027367562380

MojoGrimoire.Parse.atIndexName 12517041815464070718
```
