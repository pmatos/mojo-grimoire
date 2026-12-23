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

:::readable MojoGrimoire.Parse.WalkState MojoGrimoire.Parse.Walk MojoGrimoire.Parse.linkFuel MojoGrimoire.Parse.reportName MojoGrimoire.Parse.attempt MojoGrimoire.Parse.errorName
*Rule: where an error of a name is reported.* A wrong use of an imported name
is an error at the place of the use. It is reported in the same order as the
other errors of names in that body.
:::

:::readable MojoGrimoire.Parse.joinedName
*Definition: one name per declaration.* Files may declare the same name. The
declaration `f` of the file number `k` is written `f__k` here, so that each
name belongs to one declaration. `main` of the main file keeps its name. A
program never sees these names: a struct that is printed shows the name that
its file gives it.
:::

:::readable MojoGrimoire.Parse.lookupLocal
*Rule: the lookup of a name in a body.* A name is looked up in the innermost
block first, then in each block around it, and last in the file. Only what
stands before the use in the text counts inside a function. In each block, a
name that is bound there comes before the star imports of the block. The
star imports of a block come before the names of the blocks around it.
:::

:::readable MojoGrimoire.Parse.moduleMember MojoGrimoire.Parse.followPath MojoGrimoire.Parse.resolveName
*Rule: names of a module.* `a.n` is the name `n` of the module `a`, looked up
as in a file of `a`, so it may be something that `a` imports itself. `p.m` is
the module `m` inside the package `p` only where an `import p.m` binds `p`.
A path goes on through modules until it reaches a declaration, and what
follows, such as `.x` in `a.f().x`, is a member of a value.
:::

:::readable MojoGrimoire.Parse.expressionWords MojoGrimoire.Parse.conventionWords MojoGrimoire.Parse.splitOutside MojoGrimoire.Parse.splitGroup MojoGrimoire.Parse.splitParts MojoGrimoire.Parse.patternNames MojoGrimoire.Parse.comprehensionNames MojoGrimoire.Parse.comprehensionNames.go MojoGrimoire.Parse.renameUses
*Rule: what is no use of a name.* The name after a `.`, the name of an
argument in `f(x=1)`, and the words of the language are not looked up. The
variables of a comprehension hide other names inside its brackets.
:::

```pins

MojoGrimoire.Parse.LocalBinding 1849176338665748617

MojoGrimoire.Parse.Block 2981848194049297193

MojoGrimoire.Parse.WalkState 6586447451368778803

MojoGrimoire.Parse.Walk 5734952838663036702

MojoGrimoire.Parse.linkFuel 12278860035866162897

MojoGrimoire.Parse.reportName 2488826176244771169

MojoGrimoire.Parse.attempt 16921960275645487694

MojoGrimoire.Parse.errorName 8288539679590146713

MojoGrimoire.Parse.joinedName 15570815966574705083

MojoGrimoire.Parse.lookupLocal 15165454452307335714

MojoGrimoire.Parse.moduleMember 14090925919340799838

MojoGrimoire.Parse.followPath 6646192562473104498

MojoGrimoire.Parse.resolveName 14250260195529466538

MojoGrimoire.Parse.expressionWords 8001849521714677084

MojoGrimoire.Parse.conventionWords 15729525641612833830

MojoGrimoire.Parse.splitOutside 593652403201485292

MojoGrimoire.Parse.splitGroup 12310848745518815236

MojoGrimoire.Parse.splitParts 8504659128609063011

MojoGrimoire.Parse.patternNames 11191769561189936591

MojoGrimoire.Parse.comprehensionNames 15090279580565398542

MojoGrimoire.Parse.comprehensionNames.go 5831629617088339467

MojoGrimoire.Parse.renameUses 14965494645436695789
```
