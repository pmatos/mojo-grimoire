import VersoManual
import MojoGrimoire.Parse.ModuleRename
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What each statement binds" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.Block.bind MojoGrimoire.Parse.useOf MojoGrimoire.Parse.renameParams MojoGrimoire.Parse.renameParams.splitCommas MojoGrimoire.Parse.renameParams.weave MojoGrimoire.Parse.renameHeader
*Rule: parameters.* The parameters of a function are bound in its body, and
each one also in the types and the default values of those after it.
:::

:::readable MojoGrimoire.Parse.importError MojoGrimoire.Parse.renameImport
*Rule: imports in a function.* An import may stand in the body of a function,
and in that of a `comptime if` or `for`. It binds its names from its place to
the end of the block, and they hide those of the file. Before it, the name
still has its other meaning. A name that the block already binds is a
`duplicate`, with the exceptions for imports at file scope. An import in a
struct, a loop or an `if` is an `invalidImport`. An unknown module in an
`import` is an error even when nothing uses it. So is a wrong name of a `from`
import in a function of the main file, but not one in a `comptime if` or
`for`, whichever branch is chosen.
:::

:::readable MojoGrimoire.Parse.renameSimple
*Rule: variables.* `var`, `ref` and a local `comptime` bind their names after
the value on their line, which is looked up without them. `_ = a` may name a
module, and does nothing.
:::

:::readable MojoGrimoire.Parse.blockWords MojoGrimoire.Parse.catchesType MojoGrimoire.Parse.renameCompound MojoGrimoire.Parse.renameLine MojoGrimoire.Parse.renameLine.renameLineIn
*Rule: blocks.* A nested function is bound in the block that holds it, and its
parameters in its body. The variables of `for`, of `except e` and of
`with x as y` are bound in the body alone. The names of a pattern are bound in the block of its case. In
`except n:`, `n` is the type to
catch when it is the bare name of a struct, the file's own, a builtin one or one that it
imports from the library, also under another name (`importedStructs`), and a
new variable otherwise.
:::

:::readable MojoGrimoire.Parse.renameDeclared MojoGrimoire.Parse.renameLines MojoGrimoire.Parse.renameItem
A declaration is taken line by line: each line is looked up in the block that
holds it, and the block that it opens starts with the names it binds. What a
declaration of a file declares gets its own name (`joinedName`).
:::

```pins

MojoGrimoire.Parse.Block.bind 16909874465453040283

MojoGrimoire.Parse.useOf 8384975868555096928

MojoGrimoire.Parse.renameParams 11923499686631288518

MojoGrimoire.Parse.renameParams.splitCommas 8555348704193421330

MojoGrimoire.Parse.renameParams.weave 15469903232444616055

MojoGrimoire.Parse.renameHeader 11322856496654507817

MojoGrimoire.Parse.importError 2732816346610835139

MojoGrimoire.Parse.renameImport 11722598785566339201

MojoGrimoire.Parse.renameSimple 2251791853436057328

MojoGrimoire.Parse.blockWords 12330602894032063945

MojoGrimoire.Parse.catchesType 1693469442930524030

MojoGrimoire.Parse.renameCompound 12887549061460867190

MojoGrimoire.Parse.renameLine 9841346698406309349

MojoGrimoire.Parse.renameLine.renameLineIn 903623871929288724

MojoGrimoire.Parse.renameDeclared 11354686202883187808

MojoGrimoire.Parse.renameLines 14119502878584381516

MojoGrimoire.Parse.renameItem 4532340580368881597
```
