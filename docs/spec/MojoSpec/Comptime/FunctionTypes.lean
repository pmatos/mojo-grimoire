import VersoManual
import MojoGrimoire.Comptime.FunctionTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Function types at compile time: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.refuseTrait MojoGrimoire.Comptime.functionTy
*Definition: a function type as a type.* `def(Int) thin raises E -> Int` is a type,
and `E` in it is read before the types of the parameters and that of the result.
`raises Error` is the same as `raises`. Without `thin` it is a trait, so where a type
is needed it is a `typeMismatch`, but what is wrong with a type in it, such as a name that nothing
declares, is an error that comes first.
:::

:::readable MojoGrimoire.Comptime.withoutPacks
*Rule: a pack in a function type.* `def(x: Int, *a: *Ts) thin -> Int`, where `Ts` stands for `Int` and
`String`, is the type `def(x: Int, Int, String) thin -> Int`.
:::

```pins
MojoGrimoire.Comptime.refuseTrait 11842411192733138854

MojoGrimoire.Comptime.functionTy 15770810531620289254

MojoGrimoire.Comptime.withoutPacks 12971403951956498919
```
