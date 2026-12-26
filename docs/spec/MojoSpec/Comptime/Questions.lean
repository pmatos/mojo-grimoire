import VersoManual
import MojoGrimoire.Comptime.Questions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Questions about types: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.conforms MojoGrimoire.Comptime.State.isOpenType MojoGrimoire.Comptime.sameType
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

:::readable MojoGrimoire.Comptime.askedDType?
*Rule: questions about a parameter of the type `DType`.* `dt.is_integral()` and
the other questions (`dtypeAnswer?`) have their answers at compile time, so a
claim after `where` or a `comptime if` may ask them. In a declaration the answer
is a condition that is not known.
:::

:::readable MojoGrimoire.Comptime.dtypeLayout
*Rule: the size of a number type by its `DType`.* `size_of[dt]()` and
`align_of[dt]()` are those of `Scalar[dt]`, for a parameter `dt`, a constant or
`x.dtype`. A type of fewer than eight bits takes one byte.
:::

:::readable MojoGrimoire.Comptime.laneMember?
*Definition: the type and the number of lanes.* `x.dtype` and `x.length` belong
to the type of `x`.
:::

:::readable MojoGrimoire.Comptime.numberDType?
*Rule: the `DType` of a number type.* `UInt8.dtype` is `DType.uint8`, and `Int.dtype` is
`DType.int`. `Bool` has no `dtype`.
:::

:::readable MojoGrimoire.Comptime.layoutMisfit?
*Rule: questions about nothing.* A number or a text in the brackets of `simd_width_of`
or `bit_width_of` is `noMatchingInit`, and a name that `DType` does not have
`unknownAttribute`.
:::

```pins
MojoGrimoire.Comptime.conforms 9873553976508323624

MojoGrimoire.Comptime.sameType 1707496714607045528

MojoGrimoire.Comptime.sameDType? 5669213146325665170

MojoGrimoire.Comptime.State.isOpenType 6016026553295353337

MojoGrimoire.Comptime.askedDType? 14383887338481923064

MojoGrimoire.Comptime.laneMember? 12503673959923911647

MojoGrimoire.Comptime.dtypeLayout 6355444816100564403

MojoGrimoire.Comptime.layoutMisfit? 1483580142784942163

MojoGrimoire.Comptime.numberDType? 6464582025577216144
```
