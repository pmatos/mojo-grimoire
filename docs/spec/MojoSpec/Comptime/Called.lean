import VersoManual
import MojoGrimoire.Comptime.Called
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls of a value with parameters in brackets: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.onVector
*Rule: a method named as one of a vector.* A struct may have a method `cast[to: DType]`, or
another with the name of a method of `SIMD` that takes brackets. `x.cast[t]()` is then the method of the
type of $`x`.
:::

:::readable MojoGrimoire.Comptime.calledStruct? MojoGrimoire.Comptime.calledValue?
*Rule: parameters of `__call__`.* When the struct of $`f` declares a `__call__`
with parameters in brackets, `f(x)` is the method call `f.__call__(x)`, whose
arguments give the parameters. `f[3](x)` is `f.__call__[3](x)` when the struct
has no `__getitem__`. When it has one, `f[3]` is that subscript, and its value
is called. A closure is called by its own rule, which passes the variables that it
refers to.
:::

```pins
MojoGrimoire.Comptime.calledStruct? 8544660765774679619

MojoGrimoire.Comptime.calledValue? 16095696348268000590

MojoGrimoire.Comptime.onVector 1032791339596534275
```
