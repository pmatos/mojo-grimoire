import VersoManual
import MojoGrimoire.Comptime.NamedCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls of a name at compile time: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.callStep
*Definition: reading the call of a name.* The call of a name is replaced by one of the
declaration that it runs, with what its brackets and its arguments say.
A call of a function with `@always_inline("builtin")` and operations on indices is replaced by its value when its
arguments are known, and so is `Int(mlir_value=i)` by any name of `Int` (`indexCall?`).
The values in brackets of a function of `std.bit` and of `prefetch` are computed (`bracketCall?`).
`conforms_to(T, S)` for a struct `S` is `traitConformance`. `__mlir_type.index` itself conforms to no trait there.
:::

```pins
MojoGrimoire.Comptime.callStep 14999284481346548245
```
