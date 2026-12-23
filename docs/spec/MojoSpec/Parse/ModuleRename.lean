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
`import` is an error even when nothing uses it.
:::

:::readable MojoGrimoire.Parse.renameSimple
*Rule: variables.* `var`, `ref` and a local `comptime` bind their names after
the value on their line, which is looked up without them. `_ = a` may name a
module, and does nothing.
:::

:::readable MojoGrimoire.Parse.blockWords MojoGrimoire.Parse.catchesType MojoGrimoire.Parse.renameCompound MojoGrimoire.Parse.renameLine MojoGrimoire.Parse.renameLine.renameLineIn
*Rule: blocks.* A nested function is bound in the block that holds it, and its
parameters in its body. The variables of `for`, of `except e` and of
`with x as y` are bound in the body alone. In `except n:`, `n` is the type to
catch when it is the bare name of a struct, and a new variable otherwise.
:::

:::readable MojoGrimoire.Parse.renameDeclared MojoGrimoire.Parse.renameLines MojoGrimoire.Parse.renameItem
A declaration is taken line by line: each line is looked up in the block that
holds it, and the block that it opens starts with the names it binds. What a
declaration of a file declares gets its own name (`joinedName`).
:::

```pins

MojoGrimoire.Parse.Block.bind 12507068485009338711

MojoGrimoire.Parse.useOf 14785403994232472506

MojoGrimoire.Parse.renameParams 2131358400851507317

MojoGrimoire.Parse.renameParams.splitCommas 3717647764020836382

MojoGrimoire.Parse.renameParams.weave 5914945437470039009

MojoGrimoire.Parse.renameHeader 10763616171826709605

MojoGrimoire.Parse.importError 823433491185979580

MojoGrimoire.Parse.renameImport 7891073770304943494

MojoGrimoire.Parse.renameSimple 4337344534911804268

MojoGrimoire.Parse.blockWords 1592025435017594753

MojoGrimoire.Parse.catchesType 4071637526107882783

MojoGrimoire.Parse.renameCompound 7721947151975507147

MojoGrimoire.Parse.renameLine 8113470628905564819

MojoGrimoire.Parse.renameLine.renameLineIn 17138893232748806153

MojoGrimoire.Parse.renameDeclared 10543558639864034125

MojoGrimoire.Parse.renameLines 17100866705912544535

MojoGrimoire.Parse.renameItem 7249994788089919191
```
