import VersoManual
import MojoGrimoire.Comptime.VectorTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Vectors whose lanes are counted at compile time: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.sizeOf MojoGrimoire.Comptime.numberIn MojoGrimoire.Comptime.State.sizeValue
*Rule: numbers known at compile time.* The number of lanes of a vector, as the
size of an array, is any value of type `Int` that is known at compile time. In a
declaration with parameters it may depend on them. There, two arrays have one
type when their sizes have one normal form, and so do two vectors with one type
of lanes. A number of another type, a `Bool` and a floating-point number are
`typeMismatch`, and a variable of the running program is `valueAsType`.
:::

:::readable MojoGrimoire.Comptime.dtypeTy MojoGrimoire.Comptime.dtypeValue MojoGrimoire.Comptime.dtypeName? MojoGrimoire.Comptime.isShortMember MojoGrimoire.Comptime.isDTypeMethod MojoGrimoire.Comptime.dtypeMember MojoGrimoire.Comptime.knownMember? MojoGrimoire.Comptime.knownDType? MojoGrimoire.Comptime.namedDType MojoGrimoire.Comptime.dtypeOf? MojoGrimoire.Comptime.laneTypeIn
*Definition: values of `DType`.* `DType.uint8` is a value at compile time that
names the type of a scalar. A constant or a parameter may be one, and `.uint8`
is short for it where a `DType` is expected: in the brackets of a vector type,
of `pack_bits` and `bitcast`, and of a declaration with such a parameter.
It may be computed, as any value of compile time: `Scalar[wide(a)]` for a
function `wide` that gives a `DType`. A conditional such as
`DType.uint64 if W else DType.uint32` is the arm that its test picks. While `W` is an
unknown parameter it is neither, unless both arms are the same. When one arm is short, the other
tells whose member it is: `.MAX if c else Int.MIN` is no `DType`. A variable of the running program is no
such value (`valueAsType`), and a name that is no member is `unknownAttribute`.
A number of a type that only `DType` names, such as `float8_e3m4`, is outside the
subset, and so are the members whose names begin with `_uint`.
:::

:::readable MojoGrimoire.Comptime.numberDType? MojoGrimoire.Comptime.checkDTypeCall
*Rule: `T.dtype`.* A type of numbers or of vectors names the type of its lanes:
`Int.dtype` is `DType.int`, and `SIMD[DType.int8, 4].dtype` is `DType.int8`. It is a
constant, so `Int.dtype^` is `transferFromConstant` and `Int.dtype += 1` is
`immutablePlace`. A constant of `DType` is no function, so `DType.int8()` is
`missingMethod`.
:::

:::readable MojoGrimoire.Comptime.laneOf MojoGrimoire.Comptime.State.dtypeOf
*Rule: a number type that is a parameter.* In `def f[dt: DType](x: Scalar[dt])`
the type `Scalar[dt]` is a number type of which nothing else is known. The
declaration is checked once for it:

- A literal converts to it, also one with a fraction, and nothing else does: no
  `Int`, no `Int8` and no `Scalar[b]` for another parameter `b`. Only
  `Scalar[dt](n)`, `x.cast[b]()` and `rebind[T](x)` convert.
- It has every operation that some number type has, and what no number type has
  is an error.

Two such types are one type when their values of `DType` have one normal form.
Each call then runs the function with a known number type in place of `dt`,
which is an ordinary function. What that type does not have, such as `&` for a
`Float32`, is `violatedConstraint` there. So `x + 100` wraps for an `Int8` and
does not for an `Int`.
:::

:::readable MojoGrimoire.Comptime.vectorParams MojoGrimoire.Comptime.vectorApplied MojoGrimoire.Comptime.anyLengthCallee?
*Rule: vector types.* `SIMD[t, n]` takes a type of lanes and a number of them,
by position or by the names `dtype` and `length`, and `Scalar[t]` the first
alone. One argument more or less is `arityMismatch`; `_` leaves one open. Only a
call may lack the number of lanes: `SIMD[t](x)` has as many as $`x`.
:::

:::readable MojoGrimoire.Comptime.vectorCallee
*Definition: numbers in the brackets of an operation.* `v.slice[k, offset=2 * k]()`
is the operation with the values of its arguments: `v.slice[2, offset=4]()` for
a `k` of 2. The same holds for `p.unsafe_load[width=W]()` and `p.unsafe_store[width=W](v)`.
:::

:::readable MojoGrimoire.Comptime.isStaticType MojoGrimoire.Comptime.lengthOperation MojoGrimoire.Comptime.lengthIn?
*Rule: a number of lanes in brackets.* A parameter `W: SIMDLength` is a number of
lanes, and so is arithmetic with one on the left, as `W + 1`. Where the brackets
expect an `Int` it is one. The quotient `W // 2` of a known number of
lanes is computed: `f[4]` of `def f[W: SIMDLength](x: SIMD[DType.int8, W // 2])`
takes a vector of two lanes. With `W: Int` it stays a quotient, which is the type of no
vector.
:::

:::readable MojoGrimoire.Comptime.resizing MojoGrimoire.Comptime.resizedName
*Rule: twice and half an unknown number of lanes.* In a function with the parameter
`W`, the vectors that `join` and `interleave` give have `2 * W` lanes, which is the type
`SIMD[t, W * 2]`, or `SIMD[t, W + W]`. `split` gives vectors of `W // 2` lanes for
a `W: SIMDLength`. For a `W: Int`, and for `deinterleave`, the half is a number that the
program cannot write. So `a.join(b).split()[0]` has another type than `a`.
:::

```pins
MojoGrimoire.Comptime.sizeOf 16672518668857156394

MojoGrimoire.Comptime.numberIn 648962548404121875

MojoGrimoire.Comptime.dtypeTy 12836346690317878005

MojoGrimoire.Comptime.dtypeValue 17311526491650766792

MojoGrimoire.Comptime.dtypeName? 7801140978316195839

MojoGrimoire.Comptime.dtypeMember 18317966755537121516

MojoGrimoire.Comptime.dtypeOf? 1956526965378144589

MojoGrimoire.Comptime.laneTypeIn 2252048247818658313

MojoGrimoire.Comptime.vectorParams 14726237378990137570

MojoGrimoire.Comptime.vectorApplied 5715140589927826025

MojoGrimoire.Comptime.vectorCallee 2146742237269919637

MojoGrimoire.Comptime.isStaticType 14962170365166208575

MojoGrimoire.Comptime.lengthIn? 13906570575831337502

MojoGrimoire.Comptime.knownDType? 7128142701009461393

MojoGrimoire.Comptime.namedDType 16923236276712620404

MojoGrimoire.Comptime.laneOf 9333508428822596981

MojoGrimoire.Comptime.State.dtypeOf 3968521827465457933

MojoGrimoire.Comptime.State.sizeValue 10861970484254347486

MojoGrimoire.Comptime.isDTypeMethod 12561002951585016681

MojoGrimoire.Comptime.numberDType? 13622000616956636332

MojoGrimoire.Comptime.checkDTypeCall 1795132549493237993

MojoGrimoire.Comptime.knownMember? 9878615508546385846

MojoGrimoire.Comptime.isShortMember 3638427815091698760

MojoGrimoire.Comptime.anyLengthCallee? 14259407947480505709

MojoGrimoire.Comptime.lengthOperation 6984220039229218751

MojoGrimoire.Comptime.resizing 11521442729553084656

MojoGrimoire.Comptime.resizedName 4081057763406315634
```
