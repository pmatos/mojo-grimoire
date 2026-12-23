import VersoManual
import MojoGrimoire.Check.Binding
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.Binding` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Binding arguments to parameters: readable blocks" =>

:::moduleDocs
:::

The arguments of a call fill the parameters of its callee by their position
and by their names.

:::readable MojoGrimoire.Check.ParamKind MojoGrimoire.Check.Formal MojoGrimoire.Check.formals
*Definition: kinds of parameters.* A parameter before `/` is positional-only,
one after `*` is keyword-only, and any other is regular: an argument may be
given for it either way. An `out` parameter is the result and takes no
argument.
:::

:::readable MojoGrimoire.Check.bindArgs
*Rule: binding.* The positional arguments fill the positional-only and the
regular parameters from the left. A keyword fills the parameter of its name,
unless that one is positional-only or filled by a positional argument. A
parameter that is not filled takes its default value, wherever it stands.

When the arguments do not bind, the error is the first that holds of: a
parameter with no default value that is not filled (`arityMismatch`), a
positional argument with no parameter (`arityMismatch`), and a keyword that
fills no parameter, the first in the text (`unexpectedKeyword`).
:::

```pins

MojoGrimoire.Check.ParamKind 17068479497226501143

MojoGrimoire.Check.Formal 741165694644626865

MojoGrimoire.Check.formals 3128955966600810731

MojoGrimoire.Check.bindArgs 2324587154172548814
```
