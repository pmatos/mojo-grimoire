import VersoManual
import MojoGrimoire.Comptime.Rebind
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Rebinding a value of compile time: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.reboundNumber MojoGrimoire.Comptime.rebindCall?
*Rule: `rebind`.* `rebind[T](x)` is `x`, for a type `T` that `x` has. It lets a
declaration use what is known of a parameter: below
`comptime if dt == DType.int8`, a `Scalar[dt]` is an `Int8` only through
`rebind[Int8](x)`. For another type it is `typeMismatch`, in the calls that
reach it. A vector can be such a value too, as in `rebind[SIMD[DType.int8, 4]](x)`
below `comptime if n == 4`. `rebind[__mlir_type.index](x)` gives the index that the
variable of a loop over indices holds. `rebind` of a value that is neither a number, a `Bool`, a vector nor
an index is outside the subset. `materialize[e]()` gives the constant `e` to the running
program, and a type in the place of `e` is `typeMismatch`.
:::

```pins
MojoGrimoire.Comptime.reboundNumber 13070398030518429762

MojoGrimoire.Comptime.rebindCall? 2063708329547243094
```
