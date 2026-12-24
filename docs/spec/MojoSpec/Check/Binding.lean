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

:::readable MojoGrimoire.Check.formals
*Definition: the parameters of a declaration.* The markers and the default
values of a declaration give the kind and the default value of each of its
parameters, and `*xs` is of a kind of its own. An `out` parameter is the result
and takes no argument.
:::

:::readable MojoGrimoire.Check.spreadFormals
*Definition: the arguments of `*xs`.* It takes the positional arguments that are
left when the parameters before it have theirs, and stands for one parameter for
each of them.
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
MojoGrimoire.Check.formals 12619287922884440823

MojoGrimoire.Check.bindArgs 1746195912307087148

MojoGrimoire.Check.spreadFormals 2846835696266622834
```
