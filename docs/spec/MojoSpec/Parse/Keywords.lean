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
any other, by position or as `self=x`.
`Pointer(to=p)` makes a pointer to `p`, unless the program gives the name
`Pointer` another meaning.
:::

:::readable MojoGrimoire.Parse.copyOrMove
*Rule: copying and moving by an initializer's keyword.* `S(copy=x)` is the copy
of `x`, and `S(move=x^)` its move, of a value of the struct `S`.
:::

```pins

MojoGrimoire.Parse.valueFormals 12179069953101318853

MojoGrimoire.Parse.Bound 16240598620702269294

MojoGrimoire.Parse.bindTo 14563464516150579431

MojoGrimoire.Parse.Bound.ofCall 8079788377375426644

MojoGrimoire.Parse.TyEnv.knownArg 3009530537281282232

MojoGrimoire.Parse.Early 5097854831169754708

MojoGrimoire.Parse.TyEnv.early 10207698667604094375

MojoGrimoire.Parse.outOfTurn 8579287735111861619

MojoGrimoire.Parse.boundTo 12097554588435838672

MojoGrimoire.Parse.copyOrMove 8840956952347378022

MojoGrimoire.Parse.bindCall 7400466806126121037


MojoGrimoire.Parse.TyEnv.library? 4997594882805801113

MojoGrimoire.Parse.bindMethod 11274953781382958503
```
