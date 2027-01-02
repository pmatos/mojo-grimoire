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
`T` has the traits `K` and `L`, and `T == U` when they are one type, where a type of C counts as
the type that it turns into (`settled`). For a type
parameter the first is known only when its bounds give the trait, and the
second only when both sides are the same. Otherwise the answer is a condition
that a claim or a `comptime if` may decide. For a struct with a condition the
first is the condition, and for a type that holds values it is that of their types
(`traitParts`). The type of one function, and that of `None`, have no trait. For a type that the program
writes itself, a trait that only an extension gives does not count (`conformsIn`).
:::

:::readable MojoGrimoire.Comptime.conformsTrivially MojoGrimoire.Comptime.triviallyTraits
*Rule: trivial types.* `is_trivially_copyable[T]` holds when the type $`T` is `Copyable` and
a copy of its value copies the bits, in every part of it
(`MojoGrimoire.Parse.triviallyFlag`). `is_trivially_movable[T]` and `is_trivially_deinitable[T]` say the
same of `Movable` and a move, and of `Deinitable` and the end of a value. A borrowed handle of a library asks whether a type
is one of functions with the conventions of C in the same way. For a type parameter the
answer is a condition that is not known.
:::

:::readable MojoGrimoire.Comptime.isWhole
*Definition: whole numbers for the machine.* These are the integers, `Bool`, the vectors of both, and
`DType`. An instance of `expect` takes no others. Floating-point numbers are none, and no struct
of a program is one, even if it holds a single integer.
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
An origin in a type says nothing about its size, so the type may name a variable whose value was moved away.
The name alone of a struct with origin parameters fits neither function, `noMatchingInit`, also when a constant gives it.
:::

:::readable MojoGrimoire.Comptime.laneMember?
*Definition: the type and the number of lanes.* `x.dtype` and `x.length` belong
to the type of `x`.
:::

:::readable MojoGrimoire.Comptime.layoutMisfit?
*Rule: questions about nothing.* A number or a text in the brackets of `simd_width_of`
or `bit_width_of` is `noMatchingInit`, and a name that `DType` does not have
`unknownAttribute`.
:::

```pins
MojoGrimoire.Comptime.isWhole 11460971422956429358

MojoGrimoire.Comptime.conforms 3076667747472444171

MojoGrimoire.Comptime.sameType 1662973508812676886

MojoGrimoire.Comptime.sameDType? 14153510663700979024

MojoGrimoire.Comptime.State.isOpenType 6016026553295353337

MojoGrimoire.Comptime.askedDType? 14383887338481923064

MojoGrimoire.Comptime.laneMember? 12503673959923911647

MojoGrimoire.Comptime.dtypeLayout 7931092194684312389

MojoGrimoire.Comptime.layoutMisfit? 1483580142784942163

MojoGrimoire.Comptime.conformsTrivially 1183471719958812336

MojoGrimoire.Comptime.triviallyTraits 10366482418750780333
```
