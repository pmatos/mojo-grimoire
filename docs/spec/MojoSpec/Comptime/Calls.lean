import VersoManual
import MojoGrimoire.Comptime.Calls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls and other expressions of compile time: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.noBrackets MojoGrimoire.Comptime.staticOpen MojoGrimoire.Comptime.isOpenMethod MojoGrimoire.Comptime.methodCall MojoGrimoire.Comptime.methodStep
*Rule: calling a method.* In a call of a static method on a struct
without brackets, `Box.make(4)`, the parameters of the struct come from the
arguments. A member of a type that is itself a type constructs a value when it
is called, as in `Self.T()`. A function or a method that takes no parameters in
brackets has no brackets: `arityMismatch`, or `unexpectedKeyword` when they name
one.
The numbers in the brackets of a method of vectors
may be constants or parameters. A method that doubles or halves a number of
lanes that is not known, such as `join`, is outside the subset.
:::

:::readable MojoGrimoire.Comptime.rebindCall? MojoGrimoire.Comptime.callStep MojoGrimoire.Comptime.exprStep
*Definition: reading an expression.* Each name of compile-time code in an
expression is replaced by what it stands for, and each call by one of the
declaration, or of the C function, that it runs. `external_call` with no
arguments after it is outside the subset. The rest of the expression stays as it is.
A function of the library that stands behind a name, such as the one that gives
`stderr`, is reached like any other.
`N^`, for a constant or a type `N`, is `transferFromConstant`, and
`conforms_to(T, S)` for a struct `S` is `traitConformance`.
:::

```pins
MojoGrimoire.Comptime.staticOpen 12880035640730523666

MojoGrimoire.Comptime.isOpenMethod 5254724410592105657

MojoGrimoire.Comptime.methodCall 16061945757951218765

MojoGrimoire.Comptime.methodStep 3402972861620306480

MojoGrimoire.Comptime.callStep 7073920497931759693

MojoGrimoire.Comptime.exprStep 11649501165704843733

MojoGrimoire.Comptime.rebindCall? 2490081622708361164

MojoGrimoire.Comptime.noBrackets 5651061183947958534
```
