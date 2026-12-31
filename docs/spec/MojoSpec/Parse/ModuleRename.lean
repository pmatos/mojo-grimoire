import VersoManual
import MojoGrimoire.Parse.ModuleRename
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What each statement binds" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.Block.bind MojoGrimoire.Parse.useOf MojoGrimoire.Parse.ParamList MojoGrimoire.Parse.renameParams MojoGrimoire.Parse.renameParams.splitCommas MojoGrimoire.Parse.renameParams.weave MojoGrimoire.Parse.renameHeader
*Rule: parameters.* The parameters of a function are bound in its body, and
each one also in the types and the default values of those after it.
One in the brackets of a function may have the name of something in the
prelude, which it hides, but not that of a word of an expression such as `None`.
:::

:::readable MojoGrimoire.Parse.Block.asBody MojoGrimoire.Parse.Block.hasOwn MojoGrimoire.Parse.Block.repeatsParameter
*Rule: parameters in brackets, declared again.* A parameter in the brackets of a
function cannot be declared again by a variable, a constant or a nested function
right in the body, which is `duplicate`, but it can in a block inside the body.
The same holds in a method for the parameters of its struct:

```
struct S[n: Int]:
    def m(self):
        var n = 4      # duplicate

    def k(self):
        if True:
            var n = 4  # fine
```

The members of a struct write its parameter `n` as `Self.n`, and the name `n`
alone is nothing there, even when the prelude has that name. A function in the body of an extension may
declare a parameter of the struct again.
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
`for`, whichever branch is chosen. The extensions that such a `from` import brings are seen once the function
uses the name.
:::

:::readable MojoGrimoire.Parse.renameSimple
*Rule: variables.* `var`, `ref` and a local `comptime` bind their names after
the value on their line, which is looked up without them. In a `var` or a `ref`
that is `duplicate`, a name of nothing in its type or its value is the first
error, while in such a `comptime` it is the second. `_ = a` may name a
module, and does nothing.
:::

:::readable MojoGrimoire.Parse.blockWords MojoGrimoire.Parse.catchesType MojoGrimoire.Parse.isPlace MojoGrimoire.Parse.renameTarget MojoGrimoire.Parse.renameCompound MojoGrimoire.Parse.renameLine MojoGrimoire.Parse.renameLine.renameLineIn
*Rule: blocks.* A nested function is bound in the block that holds it, and its
parameters in its body. The variables of `for`, of `except e` and of
`with x as y` are bound in the body alone. A place there, as in
`for xs[0] in ys`, binds nothing, and its names are looked up. The names of a pattern are bound in the block of its case. In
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

MojoGrimoire.Parse.renameParams 3630766273307357209

MojoGrimoire.Parse.renameParams.splitCommas 8555348704193421330

MojoGrimoire.Parse.renameParams.weave 15469903232444616055

MojoGrimoire.Parse.renameHeader 2968463980213406938

MojoGrimoire.Parse.importError 2732816346610835139

MojoGrimoire.Parse.renameImport 18044842965761464646

MojoGrimoire.Parse.renameSimple 12546913105043807939

MojoGrimoire.Parse.blockWords 12330602894032063945

MojoGrimoire.Parse.catchesType 1693469442930524030

MojoGrimoire.Parse.renameCompound 4807365389515530588

MojoGrimoire.Parse.renameLine 339068651668929751

MojoGrimoire.Parse.renameLine.renameLineIn 903623871929288724

MojoGrimoire.Parse.renameDeclared 11354686202883187808

MojoGrimoire.Parse.renameLines 14119502878584381516

MojoGrimoire.Parse.renameItem 4532340580368881597

MojoGrimoire.Parse.ParamList 6554129532785807098

MojoGrimoire.Parse.Block.asBody 2293859880475928092

MojoGrimoire.Parse.Block.hasOwn 7290247361924151134

MojoGrimoire.Parse.Block.repeatsParameter 15930914230336093792

MojoGrimoire.Parse.isPlace 16629190304641349767

MojoGrimoire.Parse.renameTarget 17510330093701436307
```
