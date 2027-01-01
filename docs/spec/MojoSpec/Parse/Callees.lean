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

:::readable MojoGrimoire.Parse.Callee MojoGrimoire.Parse.formalParams MojoGrimoire.Parse.computedValue MojoGrimoire.Parse.marked MojoGrimoire.Parse.Callee.bindsThrough MojoGrimoire.Parse.loneStatic MojoGrimoire.Parse.onDeclared MojoGrimoire.Parse.Callee.argFor MojoGrimoire.Parse.Callee.spreadPack MojoGrimoire.Parse.Callee.spread MojoGrimoire.Parse.Callee.packFirst
*Definition: the parameters that a call sees.* A declaration has its parameters
with their kinds and default values. A call that gives each argument by
position needs binding when a declaration it may run has a keyword-only
parameter, a parameter `*xs` or `**k`, arguments for `*a: *Ts`, parameters in brackets, or a default value that is no literal, or, among
overloads, any default value. So does the call of a static method through a value, and one that may
leave out an argument of a method of a value that a call or a subscript gives, which is found once. `*xs` takes the arguments by position that are left
when the parameters before it have theirs, and stands for as many parameters. `**k`
does the same with the arguments given by other names.
:::

:::readable MojoGrimoire.Parse.funCallees MojoGrimoire.Parse.methodCallees MojoGrimoire.Parse.viewCallees MojoGrimoire.Parse.initCallees
*Rule: whose names count.* The names are those of the function or method that
is called; of the fields, for the initializer that `@fieldwise_init`
synthesizes; of the bound's method, for a method called through a type
parameter; and of the function type, for a function value. The receiver of a
method that is not static comes before every other argument. A case of an `enum`
is a value and no method, so it has no such names (`calledCase`). When several methods of a struct fit what a
trait asks for, one of the struct itself or of an extension that gives traits comes first (`isWitness`). Where the trait asks for
several methods of the name, or two traits of the parameter do, each is met by one.
:::

:::readable MojoGrimoire.Parse.throughValue MojoGrimoire.Parse.foundFreely
*Definition: methods called through a value.* The receiver fills the first
parameter of a method, and none of a static one. A place is found freely when
it is a variable or a field of one, for then finding it runs nothing. A transfer $`p`^ is not found freely:
it reads $`p`.
:::

:::readable MojoGrimoire.Parse.valueFormals MojoGrimoire.Parse.fieldFormals MojoGrimoire.Parse.bindsValue
*Definition: the parameters of a function value.* The type of a function value
gives the names, the kinds and the default values of its parameters, also
where a field holds the value. A call of it by position alone is bound too when a
parameter takes only its name, or is left its default value.
:::

```pins
MojoGrimoire.Parse.valueFormals 6950263511031970992

MojoGrimoire.Parse.fieldFormals 15836063322568540258

MojoGrimoire.Parse.bindsValue 5527565460325080314

MojoGrimoire.Parse.Callee 3368861822360616416

MojoGrimoire.Parse.formalParams 16003541989995627599

MojoGrimoire.Parse.marked 16165429779664727269

MojoGrimoire.Parse.funCallees 8359178138008803756

MojoGrimoire.Parse.methodCallees 15881413470738618402

MojoGrimoire.Parse.viewCallees 15337783041870398176

MojoGrimoire.Parse.initCallees 2072628199404999177

MojoGrimoire.Parse.computedValue 14423657968909081613

MojoGrimoire.Parse.Callee.spread 11066277895808283819

MojoGrimoire.Parse.Callee.packFirst 6874174503541211217

MojoGrimoire.Parse.onDeclared 8193509183163086013

MojoGrimoire.Parse.Callee.spreadPack 16490052412200579969

MojoGrimoire.Parse.throughValue 12032849623448828833

MojoGrimoire.Parse.foundFreely 5523664033383633894

MojoGrimoire.Parse.Callee.argFor 16795919976166347684

MojoGrimoire.Parse.Callee.bindsThrough 7560941963692421759

MojoGrimoire.Parse.loneStatic 8282635152443188412
```
