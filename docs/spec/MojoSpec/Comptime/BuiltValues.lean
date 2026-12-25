import VersoManual
import MojoGrimoire.Comptime.BuiltValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Values that a call of their type gives: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.builtFrom?
*Definition: a constant without a literal.* A constant whose type is a vector, a
static tuple or a variant is the call of its type with the values that it holds,
such as `SIMD[DType.uint8, 2](7, 8)`: the lanes, the elements, or the one value in
the variant. The value of such a call is known, and making it prints nothing. The
constant may be a parameter's value, a member of a struct, or a part of another
constant.
:::

```pins
MojoGrimoire.Comptime.builtFrom? 3418527389174754748
```
