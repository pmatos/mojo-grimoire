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
parameter, a parameter `*xs`, parameters in brackets, or a default value that is no literal, or, among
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

:::readable MojoGrimoire.Parse.throughValue MojoGrimoire.Parse.foundFreely
*Definition: methods called through a value.* The receiver fills the first
parameter of a method, and none of a static one. A place is found freely when
it is a variable or a field of one, for then finding it runs nothing.
:::

```pins
MojoGrimoire.Parse.Callee 2432317655027178568

MojoGrimoire.Parse.formalParams 8505673512058576311

MojoGrimoire.Parse.marked 15098775798923640234

MojoGrimoire.Parse.funCallees 173774074390976948

MojoGrimoire.Parse.methodCallees 9579511069070071114

MojoGrimoire.Parse.viewCallees 11700231691068077770


MojoGrimoire.Parse.initCallees 79847762263417181

MojoGrimoire.Parse.computedValue 14423657968909081613

MojoGrimoire.Parse.Callee.spread 8911077027851043236

MojoGrimoire.Parse.Callee.packFirst 6874174503541211217

MojoGrimoire.Parse.throughValue 12032849623448828833

MojoGrimoire.Parse.foundFreely 12497585955435726106

```
