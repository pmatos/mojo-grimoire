import VersoManual
import MojoGrimoire.Parse.ModuleScopes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Names inside a declaration" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.LocalBinding MojoGrimoire.Parse.Block
*Definition: scopes.* A block of a function binds names to its own parameters
and variables, which hide those of the file, and to what the imports in it
name. A struct or a trait is a block too, but the names of its members are
not in scope inside it: a bare `f` in a method is never the member `f`.
:::

:::readable MojoGrimoire.Parse.WalkState MojoGrimoire.Parse.Walk MojoGrimoire.Parse.reportName MojoGrimoire.Parse.attempt MojoGrimoire.Parse.errorName
*Rule: where an error of a name is reported.* A wrong use of an imported name
is an error at the place of the use. It is reported in the same order as the
other errors of names in that body.
:::

:::readable MojoGrimoire.Parse.joinedName MojoGrimoire.Parse.redeclaredName
*Definition: one name per declaration.* Files may declare the same name. The
declaration `f` of the file number `k` is written `f__k` here, so that each
name belongs to one declaration. `main` of the main file keeps its name. A
program never sees these names, nor the one that a constant or a parameter in
brackets gets when it is named like something of the prelude: a struct that is printed shows the name that
its file gives it.
:::

:::readable MojoGrimoire.Parse.lookupLocal
*Rule: the lookup of a name in a body.* A name is looked up in the innermost
block first, then in each block around it, and last in the file. Only what
stands before the use in the text counts inside a function. In each block, a
name that is bound there comes before the star imports of the block, and
several imports of one name count as they do in a file. The
star imports of a block come before the names of the blocks around it.
:::

:::readable MojoGrimoire.Parse.moduleMember MojoGrimoire.Parse.followPath MojoGrimoire.Parse.resolveName MojoGrimoire.Parse.namesNothing
*Rule: names of a module.* `a.n` is the name `n` of the module `a`, looked up
as in a file of `a`, so it may be something that `a` imports itself. `p.m` is
the module `m` inside the package `p` only where an `import p.m` binds `p`.
A path goes on through modules until it reaches a declaration, and what
follows, such as `.x` in `a.f().x`, is a member of a value.
:::

:::readable MojoGrimoire.Parse.noteShown MojoGrimoire.Parse.noteWaiting MojoGrimoire.Parse.shownMethod
*Rule: a method of an extension.* A call `x.strategy(…)` sees the methods that the file has by then, and
those that the imports of the blocks around it have given. Each use of a name comes before what
stands after it in the text. A name that an import in a function of the main file takes and that nothing uses
is needed after all functions of that file, and before those of the other files. In another file it never is.
:::

:::readable MojoGrimoire.Parse.expressionWords MojoGrimoire.Parse.conventionWords MojoGrimoire.Parse.splitOutside MojoGrimoire.Parse.splitGroup MojoGrimoire.Parse.splitParts MojoGrimoire.Parse.patternNames MojoGrimoire.Parse.comprehensionNames MojoGrimoire.Parse.comprehensionNames.go MojoGrimoire.Parse.renameUses
*Rule: what is no use of a name.* The name after a `.`, the name of an
argument in `f(x=1)`, and the words of the language are not looked up. A word
such as `mut` is one of these only before a name or a bracket, and `raises` only
in the type of a function: elsewhere a program may use both as names. The
variables of a comprehension hide other names inside its brackets. In
`g[Int=Bool]`, `Int` is the name of a parameter of `g`. `Self` outside a struct
is a name of nothing.
:::

```pins
MojoGrimoire.Parse.noteWaiting 6017963424280223827

MojoGrimoire.Parse.shownMethod 12018406669952825803

MojoGrimoire.Parse.noteShown 10537473373146840975

MojoGrimoire.Parse.LocalBinding 12355246534621889556

MojoGrimoire.Parse.Block 2981848194049297193

MojoGrimoire.Parse.WalkState 1726246526968069129

MojoGrimoire.Parse.Walk 17930313617213305941

MojoGrimoire.Parse.reportName 17810018683813652911

MojoGrimoire.Parse.attempt 18380506807019447612

MojoGrimoire.Parse.errorName 5370439902389345429

MojoGrimoire.Parse.joinedName 2515066296555654671

MojoGrimoire.Parse.lookupLocal 2168886840463470969

MojoGrimoire.Parse.moduleMember 2781193746587040888

MojoGrimoire.Parse.followPath 7341611717587589457

MojoGrimoire.Parse.resolveName 109421155925359792

MojoGrimoire.Parse.expressionWords 10104644605747663726

MojoGrimoire.Parse.conventionWords 3490874869704116678

MojoGrimoire.Parse.splitOutside 8628746834591578734

MojoGrimoire.Parse.splitGroup 14698742620060551339

MojoGrimoire.Parse.splitParts 9989107085257397829

MojoGrimoire.Parse.patternNames 16909683324900151967

MojoGrimoire.Parse.comprehensionNames 4179879114163461253

MojoGrimoire.Parse.comprehensionNames.go 3330216829706284645

MojoGrimoire.Parse.renameUses 16382313606302273611

MojoGrimoire.Parse.redeclaredName 4116442054572024680

MojoGrimoire.Parse.namesNothing 16157886757373480849
```
