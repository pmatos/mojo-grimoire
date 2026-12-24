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

:::readable MojoGrimoire.Parse.Callee MojoGrimoire.Parse.formalParams MojoGrimoire.Parse.computedValue MojoGrimoire.Parse.marked MojoGrimoire.Parse.Callee.spread MojoGrimoire.Parse.Callee.packFirst
*Definition: the parameters that a call sees.* A declaration has its parameters
with their kinds and default values. A call that gives each argument by
position needs binding when a declaration it may run has a keyword-only
parameter, a parameter `*xs`, arguments for `*a: *Ts`, parameters in brackets, or a default value that is no literal, or, among
overloads, any default value. `*xs` takes the arguments by position that are left
when the parameters before it have theirs, and stands for as many parameters.
:::

:::readable MojoGrimoire.Parse.funCallees MojoGrimoire.Parse.methodCallees MojoGrimoire.Parse.viewCallees MojoGrimoire.Parse.initCallees
*Rule: whose names count.* The names are those of the function or method that
is called; of the fields, for the initializer that `@fieldwise_init`
synthesizes; of the bound's method, for a method called through a type
parameter; and of the function type, for a function value. The receiver of a
method that is not static comes before every other argument.
:::

```pins
MojoGrimoire.Parse.Callee 2432317655027178568

MojoGrimoire.Parse.formalParams 15365301328466641238

MojoGrimoire.Parse.marked 1597195120370303453

MojoGrimoire.Parse.funCallees 3095134327148630867

MojoGrimoire.Parse.methodCallees 18319437925884166611

MojoGrimoire.Parse.viewCallees 4279885200588883929

MojoGrimoire.Parse.initCallees 10805457391207572803

MojoGrimoire.Parse.computedValue 14423657968909081613

MojoGrimoire.Parse.Callee.spread 8989853539497340908

MojoGrimoire.Parse.Callee.packFirst 6874174503541211217
```
