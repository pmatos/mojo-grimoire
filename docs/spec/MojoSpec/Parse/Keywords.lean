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

:::readable MojoGrimoire.Parse.Callee MojoGrimoire.Parse.formalParams MojoGrimoire.Parse.marked
*Definition: the parameters that a call sees.* A declaration has its parameters
with their kinds and default values. A call that gives each argument by
position needs binding when a declaration it may run has a keyword-only
parameter or, among overloads, a default value.
:::

:::readable MojoGrimoire.Parse.funCallees MojoGrimoire.Parse.methodCallees MojoGrimoire.Parse.viewCallees MojoGrimoire.Parse.initCallees MojoGrimoire.Parse.valueFormals
*Rule: whose names count.* The names are those of the function or method that
is called; of the fields, for the initializer that `@fieldwise_init`
synthesizes; of the bound's method, for a method called through a type
parameter; and of the function type, for a function value.
:::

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

:::readable MojoGrimoire.Parse.copyOrMove
*Rule: copying and moving by an initializer's keyword.* `S(copy=x)` is the copy
of `x`, and `S(move=x^)` its move, of a value of the struct `S`.
:::

:::readable MojoGrimoire.Parse.bindCall MojoGrimoire.Parse.bindMethod MojoGrimoire.Parse.bindBinary MojoGrimoire.Parse.bindGetter
*Rule: the forms that bind.* A call of a function, a construction, a call of a
method on a value or on its struct, and a call of a function value bind their
arguments. A method called on its struct takes its receiver as an argument like
any other, by position or as `self=x`. An operator and a subscript give their
operands by position, so a keyword-only parameter of the method that they call
is not filled.
:::

:::readable MojoGrimoire.Parse.bindPlace MojoGrimoire.Parse.bindExpr MojoGrimoire.Parse.bindList MojoGrimoire.Parse.bindCalls
*Rule: nested calls.* The calls within the arguments of a call bind before it
does.
:::

```pins

MojoGrimoire.Parse.Callee 14777466925648466560

MojoGrimoire.Parse.formalParams 2208600469779961697

MojoGrimoire.Parse.marked 17282163653347217035

MojoGrimoire.Parse.funCallees 7018954542897514383

MojoGrimoire.Parse.methodCallees 3907736575985515766

MojoGrimoire.Parse.viewCallees 7672198989814763625

MojoGrimoire.Parse.initCallees 6170555177599913288

MojoGrimoire.Parse.valueFormals 6091365464673295280

MojoGrimoire.Parse.Bound 16240598620702269294

MojoGrimoire.Parse.bindTo 15527854337054520340

MojoGrimoire.Parse.Bound.ofCall 14612515990408986504

MojoGrimoire.Parse.TyEnv.knownArg 11331117718598475009

MojoGrimoire.Parse.Early 5097854831169754708

MojoGrimoire.Parse.TyEnv.early 17040664812094927759

MojoGrimoire.Parse.outOfTurn 3998049769682598138

MojoGrimoire.Parse.boundTo 8542845280527486774

MojoGrimoire.Parse.copyOrMove 8491178043091650916

MojoGrimoire.Parse.bindCall 7511423732861861058

MojoGrimoire.Parse.bindMethod 1138548538693902044

MojoGrimoire.Parse.bindBinary 15323988044049207631

MojoGrimoire.Parse.bindGetter 17294942771798071318

MojoGrimoire.Parse.bindPlace 17889982747402230042

MojoGrimoire.Parse.bindExpr 13157716689781390259

MojoGrimoire.Parse.bindList 3415147452990305077

MojoGrimoire.Parse.bindCalls 15707764964975366589
```
