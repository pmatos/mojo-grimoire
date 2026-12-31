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

:::readable MojoGrimoire.Parse.argName MojoGrimoire.Parse.valuesMark MojoGrimoire.Parse.argument
*Rule: the name of an argument.* The name is an identifier that is not a
keyword of the language. It is a syntax error to give one name twice in a call, but for `mlir_value`, which no call takes twice,
or to write a positional argument after one given by keyword or after `**e`. `*e` and
`**e` stand for several arguments.
:::

:::readable MojoGrimoire.Parse.atIndexName
*Rule: an index by keyword.* Between brackets, a name and `=` start an index given
by keyword, and a positional one may follow it.
:::

:::readable MojoGrimoire.Parse.sliceRest
*Rule: the parts of a slice.* After the first `:` of a slice stand its end and, after a second `:`,
its step. Each may be left out, and a `,` after them starts the next index.
:::

```pins
MojoGrimoire.Parse.sliceRest 342726265207773145

MojoGrimoire.Parse.argName 14058948016587389610

MojoGrimoire.Parse.atIndexName 3287584396877897601

MojoGrimoire.Parse.valuesMark 1790534440644732345

MojoGrimoire.Parse.argument 11348295377078889850
```
