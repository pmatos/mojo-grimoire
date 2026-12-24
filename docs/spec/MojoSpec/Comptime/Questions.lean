import VersoManual
import MojoGrimoire.Comptime.Questions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Questions about types: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.conforms MojoGrimoire.Comptime.sameType
*Rule: questions about types.* `conforms_to(T, K & L)` holds when the type
`T` has the traits `K` and `L`, and `T == U` when they are one type. For a type
parameter the first is known only when its bounds give the trait, and the
second only when both sides are the same. Otherwise the answer is a condition
that a claim or a `comptime if` may decide. For a struct with a condition the
first is the condition, and for a type that holds values it is that of their types
(`traitParts`).
:::

:::readable MojoGrimoire.Comptime.sameDType?
*Rule: comparing values of `DType`.* `t == DType.uint32` and `t == .uint32` ask
whether the parameter `t` is that member. In a declaration it is not known,
as for a type parameter. One side must say more than `.uint32`, which has no
type of its own.
:::

```pins
MojoGrimoire.Comptime.conforms 9873553976508323624

MojoGrimoire.Comptime.sameType 11876443661277083607

MojoGrimoire.Comptime.sameDType? 13574545489515554208
```
