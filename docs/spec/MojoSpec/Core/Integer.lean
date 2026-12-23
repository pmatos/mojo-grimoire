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

:::readable MojoGrimoire.Core.IntKind MojoGrimoire.Core.IntKind.width MojoGrimoire.Core.IntKind.signed MojoGrimoire.Core.IntKind.name MojoGrimoire.Core.IntKind.all MojoGrimoire.Core.IntKind.ofName?
The signed types `Int8`, `Int16`, `Int32` and `Int64` have widths
8, 16, 32 and 64 bits, and `Int128` and `Int256` have 128 and 256. The
corresponding unsigned types are `UInt8`, `UInt16`, `UInt32`, `UInt64`,
`UInt128` and `UInt256`. The machine-sized types `Int` and
`UInt` are signed and unsigned respectively. Both have 64 bits on the
reference target. `Int` and `Int64` are distinct types, as are `UInt`
and `UInt64`.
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

:::readable MojoGrimoire.Core.intOfString (pin := MojoGrimoire.Core.IntKind.width)
Decimal conversion of text to `Int` accepts an optional `+` or `-`
followed by one or more ASCII decimal digits. Leading zeros are allowed.
A single underscore may separate adjacent digits. For example, the
text `" -00_42 "` gives $`-42`. No base prefix is allowed.

Only the ends of the text may contain spacing characters. These are
the space `U+0020`, the controls `U+0009` through `U+000D`, and the
separators `U+001C` through `U+001E`. A nonbreaking space is invalid.

Read from left to right. The first error raises
`String is not convertible to integer with base 10: 's'`, with the
entire original text in place of `s`, including any surrounding spaces.
For overflow, append a space and the sentence
`String expresses an integer too large to store in Int.`

Overflow occurs as soon as the signed value falls outside the range
from $`-2^{63}` to $`2^{63}-1` inclusive. It also occurs when a digit
brings the magnitude above $`922337203685477580` and is followed
immediately by a character outside the spacing set. This test precedes checking
whether that character is valid. Thus `"922337203685477581x"` reports
overflow and `"922337203685477581 x"` reports only an invalid spelling.
:::

```pins
MojoGrimoire.Core.IntKind 12538009696366988942

MojoGrimoire.Core.IntKind.width 9203908657130596544

MojoGrimoire.Core.IntKind.signed 7134836562974369357

MojoGrimoire.Core.IntKind.name 16626708407628268515

MojoGrimoire.Core.IntKind.all 2611176748517667428

MojoGrimoire.Core.IntKind.ofName? 7531744460291581496

MojoGrimoire.Core.IntKind.ofDType? 8489473890147073034

MojoGrimoire.Core.ScalarInt 3202245971167529006

MojoGrimoire.Core.ScalarInt.toInt 3700864193637525134

MojoGrimoire.Core.ScalarInt.ofInt 693476954959724768

MojoGrimoire.Core.ScalarInt.cast 18333279859197106093

MojoGrimoire.Core.intOfString 18158279182383728606
```
