import VersoManual
import MojoGrimoire.Comptime.Bind
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Arguments in brackets and their parameters: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.Suffix MojoGrimoire.Comptime.suffixes MojoGrimoire.Comptime.nameParts MojoGrimoire.Comptime.indexArgs MojoGrimoire.Comptime.isRest MojoGrimoire.Comptime.isOpen MojoGrimoire.Comptime.leftOpen
*Definition: open arguments.* In `P[3, _]` the `_` leaves its parameter
open, `b=_` does so by name, and `...` leaves open all that nothing else gives. Without
either, only the parameters before `//` stay open. A name such as `P[3].T` is read from
its left: `P`, then its arguments, then its member. A type of the library that
the program cannot name, such as that of an open file, is one name.
:::

:::readable MojoGrimoire.Comptime.Meaning.subscripts MojoGrimoire.Comptime.subscriptOf
*Rule: brackets after a constant.* Where `m` is a constant with a value, `m[at=3]` and
`m[1, 2]` are subscripts of that value, whose indices may change while the program
runs. After a function, brackets hold the arguments for its parameters.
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

:::readable MojoGrimoire.Comptime.instanceIdent MojoGrimoire.Comptime.instanceKey
*Definition: one copy for each set of values.* A function or a struct with
parameters is an ordinary function or struct for each set of values that its
parameters take, with a name of its own.
:::

:::readable MojoGrimoire.Comptime.recordTypes
*Definition: the types given to type parameters.* The program keeps those of each
declaration that stands for a generic one, since values of such a type are copied at
their last use.
:::

```pins
MojoGrimoire.Comptime.instanceIdent 9804797474500648451

MojoGrimoire.Comptime.instanceKey 17131451075489197517

MojoGrimoire.Comptime.Suffix 2910184356665964195

MojoGrimoire.Comptime.suffixes 988256095915814605

MojoGrimoire.Comptime.nameParts 454637558781904558

MojoGrimoire.Comptime.isOpen 6821160156977755075

MojoGrimoire.Comptime.assignArgs 8054197159686718925

MojoGrimoire.Comptime.meaningText 2169865558776639754

MojoGrimoire.Comptime.settledTy 216217444116525697

MojoGrimoire.Comptime.indexArgs 9951400967890006161

MojoGrimoire.Comptime.isRest 3606526062406978202

MojoGrimoire.Comptime.leftOpen 15061666142212462272

MojoGrimoire.Comptime.Meaning.subscripts 17951366426546412715

MojoGrimoire.Comptime.subscriptOf 10475364379921930219

MojoGrimoire.Comptime.recordTypes 17227164206032916713
```
