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
declares, is an error that comes first. A parameter without a name after one with a name, as in
`def(a: Int, Int) -> Int`, is `invalidType` before all of these.
:::

:::readable MojoGrimoire.Comptime.withoutOpenParams MojoGrimoire.Comptime.withoutOpen
*Rule: a generic type without its brackets in a function type.* The type of a parameter of such a function type may
be a generic type without its brackets, also in a function type inside another: nothing is wrong with
`def(List) -> Int` but that it is a trait. The type of a result may not: `def(Int) -> List` is `invalidType`.
:::

:::readable MojoGrimoire.Comptime.fieldFunction
*Rule: a function type as the type of a field.* Without `thin` it is a trait, which no field has as its type:
`var f: def(Int) -> Int` is `invalidType`, unless something is wrong with a type in it.
:::

:::readable MojoGrimoire.Comptime.withoutPacks
*Rule: a pack in a function type.* `def(x: Int, *a: *Ts) thin -> Int`, where `Ts` stands for `Int` and
`String`, is the type `def(x: Int, Int, String) thin -> Int`.
:::

```pins
MojoGrimoire.Comptime.refuseTrait 10971178229962356897

MojoGrimoire.Comptime.functionTy 15770810531620289254

MojoGrimoire.Comptime.withoutPacks 12971403951956498919

MojoGrimoire.Comptime.withoutOpenParams 13006401178430501011

MojoGrimoire.Comptime.withoutOpen 7419167965432233611

MojoGrimoire.Comptime.fieldFunction 5255950396767544017
```
