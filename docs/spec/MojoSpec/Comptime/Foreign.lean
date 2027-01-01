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
`arityMismatch`. The keyword `num_fixed_args` may follow them with a number
known at compile time. No other argument has a keyword (`unexpectedKeyword`). An error in
an argument of the call comes before an error in the brackets, unless that one
is a name that stands for nothing.
:::

:::readable MojoGrimoire.Comptime.foreignFunction
*Rule: a C function that is not called.* What a C function takes is known only from its call. So
`external_call["abs", c_int]` without one is a function that takes nothing. A variable may
hold it, but no call of the variable may give it an argument (`arityMismatch`).
:::

:::readable MojoGrimoire.Comptime.addressCallee MojoGrimoire.Comptime.addressCall
*Rule: a call of the function at an address.* A handle of a library calls its functions by their addresses
(`MojoGrimoire.Parse.dynamicSource`). The arguments and the result pass as those of `external_call` do.
:::

```pins
MojoGrimoire.Comptime.foreignCall 2781862430299143629

MojoGrimoire.Comptime.foreignResult 8548124587272838882

MojoGrimoire.Comptime.fitsRegisters 12500573811709863426

MojoGrimoire.Comptime.foreignCallee 15041613855062641744

MojoGrimoire.Comptime.callsForeign 15140194807474662389

MojoGrimoire.Comptime.foreignFunction 9681331646507090046

MojoGrimoire.Comptime.addressCallee 10795993559884822574

MojoGrimoire.Comptime.addressCall 14317095458149843767
```
