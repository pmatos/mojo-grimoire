import VersoManual
import MojoGrimoire.Comptime.Calls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls and other expressions of compile time: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.staticOpen MojoGrimoire.Comptime.isOpenMethod MojoGrimoire.Comptime.methodCall MojoGrimoire.Comptime.methodStep
*Rule: calling a method.* In a call of a static method on a struct
without brackets, `Box.make(4)`, the parameters of the struct come from the
arguments. A member of a type that is itself a type constructs a value when it
is called, as in `Self.T()`. The numbers in the brackets of a method of vectors
may be constants or parameters. A method that doubles or halves a number of
lanes that is not known, such as `join`, is outside the subset.
:::

:::readable MojoGrimoire.Comptime.nameTargets MojoGrimoire.Comptime.isMade MojoGrimoire.Comptime.methodTargets MojoGrimoire.Comptime.writtenArgs
*Definition: what takes `*a`.* In `g(*a)`, any declaration named `g` that has a
parameter for any number of arguments may take `*a`; `print`, `String` and
`write` write each argument.
:::

:::readable MojoGrimoire.Comptime.callStep MojoGrimoire.Comptime.exprStep
*Definition: reading an expression.* Each name of compile-time code in an
expression is replaced by what it stands for, and each call by one of the
declaration, or of the C function, that it runs. `external_call` with no
arguments after it is outside the subset. The rest of the expression stays as it is.
A function of the library that stands behind a name, such as the one that gives
`stderr`, is reached like any other.
`N^`, for a constant or a type `N`, is `transferFromConstant`.
:::

```pins
MojoGrimoire.Comptime.staticOpen 8146280549940479781

MojoGrimoire.Comptime.isOpenMethod 5254724410592105657

MojoGrimoire.Comptime.methodCall 10732932833960507949

MojoGrimoire.Comptime.methodStep 3402972861620306480

MojoGrimoire.Comptime.callStep 3703969290888299875

MojoGrimoire.Comptime.exprStep 4412010457981982472

MojoGrimoire.Comptime.nameTargets 14250238993217157912

MojoGrimoire.Comptime.isMade 7021871328508285679

MojoGrimoire.Comptime.methodTargets 6851787726457256612

MojoGrimoire.Comptime.writtenArgs 9562297388835965466
```
