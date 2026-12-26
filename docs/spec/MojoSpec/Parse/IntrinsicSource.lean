import VersoManual
import MojoGrimoire.Parse.IntrinsicSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What an instruction gives: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.intrinsicSource MojoGrimoire.Parse.IntrinsicResult MojoGrimoire.Parse.laneWidth? MojoGrimoire.Parse.intrinsicBase
*Rule: an instruction is a function of bits.* `llvm_intrinsic[t, R](…)` runs the
instruction that the text `t` names. It sees how many lanes its arguments have
and how wide they are, and not whether they are signed: `Int`, `UInt64` and
`Int64` are the same to it. A `Bool` is a number of one bit. On a vector it works lane by lane:

```
from std.sys import llvm_intrinsic

def main():
    print(llvm_intrinsic["llvm.ctpop", Int](7))  # 3
    var v = SIMD[DType.uint8, 2](200, 1)
    print(llvm_intrinsic["llvm.uadd.sat", SIMD[DType.uint8, 2]](v, v))  # [255, 2]
```

The name may end in the type that it works on, `llvm.ctpop.i64`, which changes
nothing. An instruction that is not below, or one whose arguments do not fit it,
is outside this semantics.
:::

:::readable MojoGrimoire.Parse.laneSource
*Definition: instructions on one lane.* `ctpop` counts the bits that are set,
`ctlz` those that are not above the highest one that is, and `cttz` those below
the lowest. `bitreverse` and `bswap` turn the order of the bits or the bytes
around. `fshl` shifts the bits of `x` and `y`, side by side, to the left and
gives the upper half, and `fshr` to the right and gives the lower half. The
distance is taken modulo the width. `uadd.sat` and its relatives stop at the
least or the greatest number, where `+` and `-` start again. The letter `s`
or `u` before `add`, `sub`, `max` and `min` says whether the lanes count as
signed.
:::

:::readable MojoGrimoire.Parse.floatLaneSource MojoGrimoire.Parse.laneFunctions MojoGrimoire.Parse.importedByLanes
*Definition: instructions on floating-point lanes.* `floor`, `ceil`, `trunc`, `sqrt`,
`fabs`, `copysign` and `fma` are the functions of those names. `roundeven`, `rint` and
`nearbyint` round to the nearest whole number, and of two that are equally near to the even one;
`round` takes the one further from zero. `minnum` and `maxnum` give the other
argument for a NaN, while `minimum` and `maximum` give a NaN, and count
`-0.0` as less than `0.0`. `fmuladd` is `fma`.
:::

:::readable MojoGrimoire.Parse.reduction?
*Definition: instructions that make one lane of all.* `vector.reduce.add` and
its relatives do what the methods `reduce_add` and so on of a vector do.
:::

:::readable MojoGrimoire.Parse.overflowSource MojoGrimoire.Parse.packSource
*Definition: arithmetic that tells what it lost.* `uadd.with.overflow` and its
relatives give two results: the number that `+`, `-` or `*` gives, and whether
it differs from the exact one. The type of the result is
`_RegisterPackType[R, Bool]`. For vectors both results have a lane for each.
:::

:::readable MojoGrimoire.Parse.x86Source
*Definition: instructions of an x86-64 processor.* `addcarry` gives the carry and
the low word of `x + y`, plus one if the carry before it is not 0. Any value but
0 counts as a carry. `subborrow` does the same for `x - y`, less one:

```
from std.sys import llvm_intrinsic
from std.sys.intrinsics import _RegisterPackType

def main():
    comptime Pack = _RegisterPackType[UInt8, UInt64]
    var r = llvm_intrinsic["llvm.x86.addcarry.64", Pack](UInt8(1), ~UInt64(0), UInt64(4))
    print(r[0], r[1])  # 1 4
```

`movmsk` and `pmovmskb` gather the highest bit of each lane, that of the first
lane lowest. `pmadd.wd` multiplies the lanes in pairs and adds each two
neighbours.
:::

```pins

MojoGrimoire.Parse.intrinsicSource 1666233811340004535

MojoGrimoire.Parse.IntrinsicResult 7958779870035388642

MojoGrimoire.Parse.laneWidth? 2674590132725260485

MojoGrimoire.Parse.intrinsicBase 6653805545915105168

MojoGrimoire.Parse.laneSource 9670616319778303661

MojoGrimoire.Parse.reduction? 3999900523091704999

MojoGrimoire.Parse.overflowSource 11765201765597980018

MojoGrimoire.Parse.packSource 16899106140374185954

MojoGrimoire.Parse.x86Source 14030866725707313239

MojoGrimoire.Parse.floatLaneSource 1249409246879423360

MojoGrimoire.Parse.laneFunctions 4595855314501079315

MojoGrimoire.Parse.importedByLanes 1717612816712331179
```
