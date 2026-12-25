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
parameters, and `*xs` and `**k` are each of a kind of their own. An `out` parameter is the result
and takes no argument.
:::

:::readable MojoGrimoire.Check.spreadFormals
*Definition: the arguments of `*xs`.* It takes the positional arguments that are
left when the parameters before it have theirs, and stands for one parameter for
each of them.
:::

:::readable MojoGrimoire.Check.spareKeywords MojoGrimoire.Check.spreadKeywords
*Definition: the arguments of `**k`.* It takes each argument given by a name that no
other parameter takes, and stands for one parameter for each of them. A name whose
parameter a positional argument fills is among them, so with
`def f(a: Int, var **k: Int)` the call `f(1, a=4)` gives `a` the value 1 and `k` the
key `"a"`. The argument `**e` stands for all of `k`.
:::

:::readable MojoGrimoire.Check.bindArgs
*Rule: binding.* The positional arguments fill the positional-only and the
regular parameters from the left. A keyword fills the parameter of its name,
unless that one is positional-only or filled by a positional argument. A
parameter that is not filled takes its default value, wherever it stands.

When the arguments do not bind, the error is the first that holds of: a
parameter with no default value that is not filled (`arityMismatch`), a
positional argument with no parameter (`arityMismatch`), and a keyword that
fills no parameter, the first in the text (`unexpectedKeyword`). An argument `**e`
fills only `**k`, and only when no other argument is for it. A call that needs it for
another parameter is `badUnpack`.
:::

```pins
MojoGrimoire.Check.formals 13509476857689341272

MojoGrimoire.Check.bindArgs 5708724677047582221

MojoGrimoire.Check.spreadFormals 2846835696266622834

MojoGrimoire.Check.spareKeywords 12116120800181255843

MojoGrimoire.Check.spreadKeywords 15748276124984413828
```
