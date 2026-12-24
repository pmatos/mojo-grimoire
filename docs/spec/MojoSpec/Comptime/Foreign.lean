import VersoManual
import MojoGrimoire.Comptime.Foreign
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Naming a C function: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.callsForeign
*Definition: calling a C function.* `external_call` calls a C function when the
file imports it and nothing nearer has that name.
:::

:::readable MojoGrimoire.Comptime.foreignCallee
*Rule: the name of the function.* The first argument in brackets is a text
known at compile time: a literal, or a constant or a parameter that is one. A
variable there is `valueAsType`, and a number `typeMismatch`.
:::

:::readable MojoGrimoire.Comptime.fitsRegisters MojoGrimoire.Comptime.foreignResult
*Rule: the type of the result.* The second argument in brackets is the type of
the result. Its values must fit in the registers of the machine, as numbers do,
and structs, tuples and `Optional`s made of them. Another type, such as
`String`, is a `typeMismatch`, and so is `None`, which is a value here. A C
function that gives nothing has the result `NoneType`. A name that stands for
nothing is `unknownVariable`.
:::

:::readable MojoGrimoire.Comptime.foreignCall
*Rule: the call.* A call needs both arguments in brackets, or it is an
`arityMismatch`. No argument has a keyword (`unexpectedKeyword`). An error in
an argument of the call comes before an error in the brackets, unless that one
is a name that stands for nothing.
:::

```pins
MojoGrimoire.Comptime.callsForeign 15140194807474662389

MojoGrimoire.Comptime.foreignCallee 15041613855062641744

MojoGrimoire.Comptime.fitsRegisters 16588882548818613672

MojoGrimoire.Comptime.foreignResult 16632973761167058744

MojoGrimoire.Comptime.foreignCall 8543776996840510877
```
