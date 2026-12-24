import VersoManual
import MojoGrimoire.Parse.Callees
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.Callees` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Declarations a call may run: readable blocks" =>

:::moduleDocs
:::

A call binds its arguments to the parameters of the declaration that it runs, or of each of several.

:::readable MojoGrimoire.Parse.Callee MojoGrimoire.Parse.formalParams MojoGrimoire.Parse.computedValue MojoGrimoire.Parse.marked
*Definition: the parameters that a call sees.* A declaration has its parameters
with their kinds and default values. A call that gives each argument by
position needs binding when a declaration it may run has a keyword-only
parameter, or a default value that is no literal, or, among overloads, any
default value.
:::

:::readable MojoGrimoire.Parse.funCallees MojoGrimoire.Parse.methodCallees MojoGrimoire.Parse.viewCallees MojoGrimoire.Parse.initCallees
*Rule: whose names count.* The names are those of the function or method that
is called; of the fields, for the initializer that `@fieldwise_init`
synthesizes; of the bound's method, for a method called through a type
parameter; and of the function type, for a function value.
:::

```pins
MojoGrimoire.Parse.Callee 13640460736652066699

MojoGrimoire.Parse.formalParams 8505673512058576311

MojoGrimoire.Parse.marked 7887968707128596462

MojoGrimoire.Parse.funCallees 17096556399743852770

MojoGrimoire.Parse.methodCallees 17355886052329311973

MojoGrimoire.Parse.viewCallees 8291122519776710469

MojoGrimoire.Parse.initCallees 14692367308338437682

MojoGrimoire.Parse.computedValue 14423657968909081613
```
