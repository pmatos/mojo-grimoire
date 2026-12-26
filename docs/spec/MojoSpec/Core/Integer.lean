import VersoManual
import MojoGrimoire.Core.Integer
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar integer types and conversions" =>

:::moduleDocs
:::

An integer scalar is one lane. Its type determines how many bits it
holds and what value those bits represent.

:::readable MojoGrimoire.Core.IntKind MojoGrimoire.Core.IntKind.width MojoGrimoire.Core.IntKind.signed MojoGrimoire.Core.IntKind.settled MojoGrimoire.Core.IntKind.foreign MojoGrimoire.Core.IntKind.unwritten MojoGrimoire.Core.settledNames MojoGrimoire.Core.IntKind.name MojoGrimoire.Core.IntKind.isParam MojoGrimoire.Core.numberParamMark MojoGrimoire.Core.IntKind.all MojoGrimoire.Core.IntKind.ofName?
The signed types `Int8`, `Int16`, `Int32` and `Int64` have widths
8, 16, 32 and 64 bits, and `Int128` and `Int256` have 128 and 256. The
corresponding unsigned types are `UInt8`, `UInt16`, `UInt32`, `UInt64`,
`UInt128` and `UInt256`. The machine-sized types `Int` and
`UInt` are signed and unsigned respectively. Both have 64 bits on the
reference target. `Int` and `Int64` are distinct types, as are `UInt`
and `UInt64`. Five types of C, such as `c_long`, are types of their own as well. Each of them
has the values and the operations of another type, `Int64` for `c_long`, and turns into that
type once the program is checked. One more kind stands for a number type that is a parameter, while
a declaration is checked for all of them.
:::

:::readable MojoGrimoire.Core.IntKind.ofDType?
The lower-case spelling of each name gives its `DType` field.
`Int8`, `Scalar[DType.int8]` and `SIMD[DType.int8, 1]` name the
same type. The machine-sized types use `DType.int` and `DType.uint`.
A `SIMD` with a lane count other than one is outside the scalar types.
:::

:::readable MojoGrimoire.Core.ScalarInt MojoGrimoire.Core.ScalarInt.toInt
Read the $`w` bits of a scalar as a natural number $`u` in the range
$`0 \leq u < 2^w`. The value is $`u` unless the type is signed and the
high bit is set. In that case the value is $`u - 2^w`. For example, eight
one bits give $`-1` in `Int8` and $`255` in `UInt8`.
:::

:::readable MojoGrimoire.Core.ScalarInt.ofInt MojoGrimoire.Core.ScalarInt.cast
Conversion between integer types takes the source's mathematical value
modulo $`2^w`, where $`w` is the destination width. Read the resulting
bits according to the new type.
Thus `Int8(128)` gives $`-128` and `UInt8(-1)` gives $`255`.
Widening a signed value extends its sign. Widening an unsigned value
fills the high bits with zeros. For example, `Int16(Int8(-1))` is
$`-1`, while `Int16(UInt8(-1))` is $`255`. Converting the largest
`UInt64` to `Int` preserves all its bits and gives $`-1`.
:::

```pins
MojoGrimoire.Core.IntKind 15011197172260232647

MojoGrimoire.Core.IntKind.width 4239603823089254774

MojoGrimoire.Core.IntKind.signed 8418571398775359591

MojoGrimoire.Core.IntKind.name 14541495219101256760

MojoGrimoire.Core.IntKind.all 2611176748517667428

MojoGrimoire.Core.IntKind.ofName? 6137993131004951106

MojoGrimoire.Core.IntKind.ofDType? 16163084870124595850

MojoGrimoire.Core.ScalarInt 3202245971167529006

MojoGrimoire.Core.ScalarInt.toInt 3700864193637525134

MojoGrimoire.Core.ScalarInt.ofInt 693476954959724768

MojoGrimoire.Core.ScalarInt.cast 18333279859197106093

MojoGrimoire.Core.IntKind.isParam 13006649576733751161

MojoGrimoire.Core.numberParamMark 15563528771267670860

MojoGrimoire.Core.IntKind.settled 3317455585187954571

MojoGrimoire.Core.IntKind.foreign 15403055843626491657

MojoGrimoire.Core.IntKind.unwritten 10357685913333073085

MojoGrimoire.Core.settledNames 15389827604333801858
```
