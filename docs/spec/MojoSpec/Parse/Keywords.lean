import VersoManual
import MojoGrimoire.Parse.Keywords
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.Keywords` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Calls with arguments given by keyword: readable blocks" =>

:::moduleDocs
:::

A call that gives an argument by keyword, or whose callee has a keyword-only
parameter, passes its arguments as binding tells.

:::readable MojoGrimoire.Parse.Bound MojoGrimoire.Parse.bindTo MojoGrimoire.Parse.Bound.ofCall MojoGrimoire.Parse.TyEnv.knownArg
*Rule: binding and overloads.* Among overloads, those that the arguments do not
bind to are dropped, and the types of the arguments that the call gives rank
the others. When none is left, no declaration matches; when several fit equally
well, the call is ambiguous.
:::

:::readable MojoGrimoire.Parse.Early MojoGrimoire.Parse.TyEnv.early MojoGrimoire.Parse.outOfTurn MojoGrimoire.Parse.boundTo
*Rule: the order of evaluation.* The calls nested in the arguments and the
temporaries that the arguments make run in the order of the text. Every later
step goes in the order of the parameters: conversions, copies, the getters of
late subscripts, reads and transfers. The two orders differ only where some
argument has an effect before those later steps. Default values come after the
arguments that the call gives.
:::

:::readable MojoGrimoire.Parse.valueFormals
*Definition: the parameters of a function value.* They have the names that the
function type gives. A parameter that the type does not name takes its argument
by position alone.
:::

:::readable MojoGrimoire.Parse.TyEnv.library?
*Rule: a call of the standard library.* It binds its arguments to the names that
the library gives its parameters.
:::

:::readable MojoGrimoire.Parse.bindCall MojoGrimoire.Parse.bindMethod
*Rule: the calls that bind.* A call of a function, a construction, a call of a
method on a value or on its struct, and a call of a function value bind their
arguments. A method called on its struct takes its receiver as an argument like
any other, by position or as `self=x`. A construction of a vector takes no
argument by name but `fill`.
:::

:::readable MojoGrimoire.Parse.copyOrMove
*Rule: copying and moving by an initializer's keyword.* `S(copy=x)` is the copy
of `x`, and `S(move=x^)` its move, of a value of the struct `S`.
:::

```pins

MojoGrimoire.Parse.valueFormals 6091365464673295280
MojoGrimoire.Parse.Bound 16240598620702269294

MojoGrimoire.Parse.bindTo 17773026877172249751

MojoGrimoire.Parse.Bound.ofCall 14612515990408986504

MojoGrimoire.Parse.TyEnv.knownArg 11331117718598475009

MojoGrimoire.Parse.Early 5097854831169754708

MojoGrimoire.Parse.TyEnv.early 17040664812094927759

MojoGrimoire.Parse.outOfTurn 3998049769682598138

MojoGrimoire.Parse.boundTo 8542845280527486774

MojoGrimoire.Parse.copyOrMove 8491178043091650916

MojoGrimoire.Parse.bindCall 14620792260479504429

MojoGrimoire.Parse.TyEnv.library? 8656021891144365664

MojoGrimoire.Parse.bindMethod 6403117678781490751
```
