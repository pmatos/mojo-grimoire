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

:::readable MojoGrimoire.Comptime.calledStruct? MojoGrimoire.Comptime.calledValue? MojoGrimoire.Comptime.entryFields
*Rule: parameters of `__call__`.* When the struct of $`f` declares a `__call__`
with parameters in brackets, `f(x)` is the method call `f.__call__(x)`, whose
arguments give the parameters. `f[3](x)` is `f.__call__[3](x)` when the struct
has no `__getitem__`. When it has one, `f[3]` is that subscript, and its value
is called. `v.f(x)` calls the value in the field `f` of `v` in the same way, also in an entry of a
dictionary, `e.key(x)` and `e.value(x)`. A closure is called by its own rule, which passes the variables that it
refers to.
:::

```pins
MojoGrimoire.Comptime.calledStruct? 13234214788839782969

MojoGrimoire.Comptime.calledValue? 13169083952396014731

MojoGrimoire.Comptime.entryFields 5168432970270601140

MojoGrimoire.Comptime.onVector 15567750397076993637
```
