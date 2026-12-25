import VersoManual
import MojoGrimoire.Comptime.VectorTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Vectors whose lanes are counted at compile time: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.lengthTy MojoGrimoire.Comptime.State.doubledKey? MojoGrimoire.Comptime.sizeOf MojoGrimoire.Comptime.noteLanes MojoGrimoire.Comptime.numberIn MojoGrimoire.Comptime.State.sizeValue
*Rule: numbers known at compile time.* The number of lanes of a vector, as the
size of an array, is any value of type `Int` that is known at compile time. In a
declaration with parameters it may depend on them. There, two arrays have one
type when their sizes have one normal form, and so do two vectors with one type
of lanes. So for a vector `a` of `W` lanes, `a.join(a)` has the type of a vector of `2 * W` lanes. Half of an
unknown number of lanes, as `split` gives, is outside the subset. A number of another type, a `Bool` and a floating-point number are
`typeMismatch`, and a variable of the running program is `valueAsType`.
:::

:::readable MojoGrimoire.Comptime.dtypeTy MojoGrimoire.Comptime.dtypeValue MojoGrimoire.Comptime.dtypeName? MojoGrimoire.Comptime.isShortMember MojoGrimoire.Comptime.otherDTypes MojoGrimoire.Comptime.isDTypeMethod MojoGrimoire.Comptime.dtypeMember MojoGrimoire.Comptime.knownDType? MojoGrimoire.Comptime.namedDType MojoGrimoire.Comptime.dtypeOf? MojoGrimoire.Comptime.laneTypeIn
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
The members that name types without a section here, such as `invalid`, are
outside the subset, and so are the static methods of `DType`.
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

:::readable MojoGrimoire.Comptime.vectorParams MojoGrimoire.Comptime.vectorApplied
*Rule: vector types.* `SIMD[t, n]` takes a type of lanes and a number of them,
by position or by the names `dtype` and `length`, and `Scalar[t]` the first
alone. One argument more or less is `arityMismatch`; `_` leaves one open.
:::

:::readable MojoGrimoire.Comptime.vectorCallee
*Definition: numbers in the brackets of an operation.* `v.slice[k, offset=2 * k]()`
is the operation with the values of its arguments: `v.slice[2, offset=4]()` for
a `k` of 2. The same holds for `p.unsafe_load[width=W]()` and `p.unsafe_store[width=W](v)`.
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

MojoGrimoire.Comptime.sizeOf 660044020862107742

MojoGrimoire.Comptime.numberIn 648962548404121875

MojoGrimoire.Comptime.dtypeTy 12836346690317878005

MojoGrimoire.Comptime.dtypeValue 17311526491650766792

MojoGrimoire.Comptime.dtypeName? 7801140978316195839

MojoGrimoire.Comptime.dtypeMember 6260103190241570996

MojoGrimoire.Comptime.dtypeOf? 14876421101509419388

MojoGrimoire.Comptime.laneTypeIn 2252048247818658313

MojoGrimoire.Comptime.vectorParams 14726237378990137570

MojoGrimoire.Comptime.vectorApplied 5715140589927826025

MojoGrimoire.Comptime.vectorCallee 2146742237269919637

MojoGrimoire.Comptime.isStaticType 14962170365166208575

MojoGrimoire.Comptime.lengthOperators 11899643466137620841

MojoGrimoire.Comptime.lengthIn? 16524285353768510964

MojoGrimoire.Comptime.asInt 12708994159475270614

MojoGrimoire.Comptime.takesLength 7609772702938885185

MojoGrimoire.Comptime.otherDTypes 8156455199652627995

MojoGrimoire.Comptime.knownDType? 9467146482770991335

MojoGrimoire.Comptime.namedDType 6126695001580036058

MojoGrimoire.Comptime.laneOf 10357252447955066856

MojoGrimoire.Comptime.State.dtypeOf 3968521827465457933

MojoGrimoire.Comptime.State.sizeValue 10861970484254347486

MojoGrimoire.Comptime.State.doubledKey? 10675055539115009542

MojoGrimoire.Comptime.noteLanes 484739185926842250

MojoGrimoire.Comptime.isDTypeMethod 6249985068239584011

MojoGrimoire.Comptime.isShortMember 3638427815091698760
```
