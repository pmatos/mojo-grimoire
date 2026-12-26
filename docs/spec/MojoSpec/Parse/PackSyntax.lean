import VersoManual
import MojoGrimoire.Parse.PackSyntax
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reading a parameter of a function type: readable blocks" =>

:::moduleDocs
:::

What a function type may write before the type of a parameter.

:::readable MojoGrimoire.Parse.fnConv
*Definition: the convention.* A parameter of a function type may be `mut`, `var`, `ref` or `imm`, and
is read when no convention is written. `out` and `deinit` are not allowed, and neither is `ref`
before a `*`.
:::

:::readable MojoGrimoire.Parse.atNamed MojoGrimoire.Parse.atPack MojoGrimoire.Parse.fnPack
*Definition: any number of arguments.* A `*` or `**` after the convention says that the
parameter takes any number of arguments, by position or by name. A name may follow, as in a declaration:

```
def(*Int) thin -> Int
def(first: Int, var *rest: String, sep: Int) thin
def(var **k: Int) thin
```

`*Int` with no name is the first parameter of its list, and each one after it has a name.
:::

:::readable MojoGrimoire.Parse.fnParamTy
*Grammar: the type of a parameter that takes any number of arguments.* In a function type it may be `*Ts`, for the types
of a pack: `def(*a: *Ts) thin -> Int`.
:::

```pins
MojoGrimoire.Parse.fnConv 6875224036314421343

MojoGrimoire.Parse.atNamed 9850731695414746430

MojoGrimoire.Parse.atPack 16942057242472366069

MojoGrimoire.Parse.fnPack 6281969537600384819

MojoGrimoire.Parse.fnParamTy 5412717997327813371
```
