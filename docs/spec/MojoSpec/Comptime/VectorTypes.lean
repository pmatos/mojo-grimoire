import VersoManual
import MojoGrimoire.Comptime.VectorTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Vectors whose lanes are counted at compile time: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.lengthTy MojoGrimoire.Comptime.sizeOf MojoGrimoire.Comptime.numberIn
*Rule: numbers known at compile time.* The number of lanes of a vector, as the
size of an array, is any value of type `Int` that is known at compile time. In a
declaration with parameters it may depend on them. There, two arrays have one
type when their sizes have one normal form, and so do two vectors with one type
of lanes. A number of another type, a `Bool` and a floating-point number are
`typeMismatch`, and a variable of the running program is `valueAsType`.
:::

:::readable MojoGrimoire.Comptime.dtypeTy MojoGrimoire.Comptime.dtypeValue MojoGrimoire.Comptime.dtypeName? MojoGrimoire.Comptime.dtypeMember MojoGrimoire.Comptime.dtypeOf? MojoGrimoire.Comptime.laneTypeIn
*Definition: values of `DType`.* `DType.uint8` is a value at compile time that
names the type of a scalar. A constant or a parameter may be one, and `.uint8`
is short for it where a `DType` is expected: in the brackets of a vector type,
of `pack_bits` and `bitcast`, and of a declaration with such a parameter.
Values of `DType` in the running program, and vectors whose type of lanes is a
parameter, are outside the subset.
:::

:::readable MojoGrimoire.Comptime.vectorParams MojoGrimoire.Comptime.vectorApplied
*Rule: vector types.* `SIMD[t, n]` takes a type of lanes and a number of them,
by position or by the names `dtype` and `length`, and `Scalar[t]` the first
alone. One argument more is `arityMismatch`. One left out is outside the
subset.
:::

:::readable MojoGrimoire.Comptime.vectorCallee
*Definition: numbers in the brackets of an operation.* `v.slice[k, offset=2 * k]()`
is the operation with the values of its arguments: `v.slice[2, offset=4]()` for
a `k` of 2.
:::

:::readable MojoGrimoire.Comptime.isStaticType MojoGrimoire.Comptime.lengthOperators MojoGrimoire.Comptime.lengthIn? MojoGrimoire.Comptime.asInt MojoGrimoire.Comptime.takesLength
*Rule: the type `SIMDLength`.* A parameter `W: SIMDLength` is a number of lanes.
It converts to an `Int`: in a comparison, a shift, `range(W)`, a number type
`Int(W)`, an index, the right operand of an `Int`, and where an `Int` is stored
or returned. Arithmetic with such a number on the left gives another one:
`W + 1` is a `SIMDLength`, and `1 + W` an `Int`. Any other use of one, such as
printing it, is outside the subset.
:::

```pins

MojoGrimoire.Comptime.lengthTy 15525357633319312688

MojoGrimoire.Comptime.sizeOf 16672518668857156394

MojoGrimoire.Comptime.numberIn 648962548404121875

MojoGrimoire.Comptime.dtypeTy 12836346690317878005

MojoGrimoire.Comptime.dtypeValue 17311526491650766792

MojoGrimoire.Comptime.dtypeName? 8479165728753243847

MojoGrimoire.Comptime.dtypeMember 8980017178181642896

MojoGrimoire.Comptime.dtypeOf? 16703391120960938923

MojoGrimoire.Comptime.laneTypeIn 16712868016030345951

MojoGrimoire.Comptime.vectorParams 14726237378990137570

MojoGrimoire.Comptime.vectorApplied 4001300954604452605

MojoGrimoire.Comptime.vectorCallee 196770828316759164

MojoGrimoire.Comptime.isStaticType 14962170365166208575

MojoGrimoire.Comptime.lengthOperators 11899643466137620841

MojoGrimoire.Comptime.lengthIn? 16524285353768510964

MojoGrimoire.Comptime.asInt 12708994159475270614

MojoGrimoire.Comptime.takesLength 7609772702938885185
```
