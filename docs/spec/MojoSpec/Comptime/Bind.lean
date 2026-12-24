import VersoManual
import MojoGrimoire.Comptime.Bind
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Arguments in brackets and their parameters: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.Suffix MojoGrimoire.Comptime.suffixes MojoGrimoire.Comptime.nameParts MojoGrimoire.Comptime.indexArgs MojoGrimoire.Comptime.BracketArg.isOpen
*Definition: open arguments.* In `P[3, _]` the `_` leaves its parameter
open, and `*` leaves open all that follow. A name such as `P[3].T` is read from
its left: `P`, then its arguments, then its member. A type of the library that
the program cannot name, such as that of an open file, is one name.
:::

:::readable MojoGrimoire.Comptime.assignArgs
*Rule: which parameter an argument in brackets fills.* Arguments without a
name fill the parameters in order, but for those after `*` and those before
`//`. `x=e` fills the parameter `x`. The arguments left over go to the variadic
parameter, and are `arityMismatch` when there is none. A name that no
parameter has is an error, and so is a parameter filled twice.
:::

:::readable MojoGrimoire.Comptime.meaningText MojoGrimoire.Comptime.settledTy
*Definition: instances.* The arguments of a declaration, by the normal forms
of its values, name one instance of it. So `P[1 + 2]` and `P[3]` are one type.
:::

```pins
MojoGrimoire.Comptime.Suffix 2910184356665964195

MojoGrimoire.Comptime.suffixes 988256095915814605

MojoGrimoire.Comptime.nameParts 454637558781904558

MojoGrimoire.Comptime.BracketArg.isOpen 13585262082921022524

MojoGrimoire.Comptime.assignArgs 12022702801801561827

MojoGrimoire.Comptime.meaningText 17315414188838603675

MojoGrimoire.Comptime.settledTy 216217444116525697

MojoGrimoire.Comptime.indexArgs 9951400967890006161
```
