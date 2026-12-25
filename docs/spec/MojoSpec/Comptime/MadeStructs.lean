import VersoManual
import MojoGrimoire.Comptime.MadeStructs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Values of structs from compile time: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.madeInit MojoGrimoire.Comptime.runsDestructor MojoGrimoire.Comptime.makeCase MojoGrimoire.Comptime.makeStruct
*Definition: values of structs.* A value of a struct at compile time is that
of its fields. To make it, no initializer of the program runs. When it dies, its
destructor runs as that of any other value. A value of an `enum` or a `union` is
made by its case.
:::

:::readable MojoGrimoire.Comptime.runningDType
*Rule: a `DType` of compile time in the running program.* A constant or a
parameter of the type `DType` is an ordinary value where the program uses it as
one: `print(dt)` in `def f[dt: DType]()` prints `int8` for the call
`f[DType.int8]()`.
:::

:::readable MojoGrimoire.Comptime.runningLength
*Rule: a number of lanes of compile time in the running program.* A parameter or a
constant of the type `SIMDLength` is an ordinary value there too: `var n = W`
makes a variable of that type.
:::

:::readable MojoGrimoire.Comptime.shownField?
*Definition: a field of a value.* A value of compile time that shows its fields
gives each of them.
:::

```pins
MojoGrimoire.Comptime.madeInit 7272636663410961749

MojoGrimoire.Comptime.runsDestructor 5611597257370822122

MojoGrimoire.Comptime.makeStruct 18100595637264436820

MojoGrimoire.Comptime.runningDType 16248444654724472454

MojoGrimoire.Comptime.makeCase 10076654157665782054

MojoGrimoire.Comptime.shownField? 16134918015088402652

MojoGrimoire.Comptime.runningLength 3325111828569709313
```
