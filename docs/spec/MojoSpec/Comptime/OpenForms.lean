import VersoManual
import MojoGrimoire.Comptime.OpenForms
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Function types with open arguments: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.leavesOpen MojoGrimoire.Comptime.openForm MojoGrimoire.Comptime.openFormTy MojoGrimoire.Comptime.openFormSig MojoGrimoire.Comptime.openFormParams MojoGrimoire.Comptime.withOpenForms
*Rule: an argument of an open type in a function type.* `def(Some[Writable]) -> None` takes an argument
of any type that is `Writable`. That type is a parameter in brackets with no name, so
`def[](Some[Writable]) -> None` says the same. Empty brackets say nothing else: `def[](Int) -> Int` is `def(Int) -> Int`. The parameters that open arguments give come after those that are
written, in the order of the arguments. Two function types, or a function and a function type, are
compared in this form.
:::

```pins
MojoGrimoire.Comptime.leavesOpen 2348819205913137957

MojoGrimoire.Comptime.openForm 10780702366125331987

MojoGrimoire.Comptime.openFormTy 446295336191276256

MojoGrimoire.Comptime.openFormSig 16244190482048980374

MojoGrimoire.Comptime.openFormParams 7364478060193337292

MojoGrimoire.Comptime.withOpenForms 25881605583385458
```
