import MojoGrimoire.Core.Float

/-!
Bit layouts and exact values of the eight ordinary floating-point formats
(#1028). The byte-sized formats reserve different encodings for NaN.
-/

namespace MojoGrimoireTest.Core.Float

open MojoGrimoire.Core

#guard FloatFormat.float64.width == 64
#guard FloatFormat.float32.width == 32
#guard FloatFormat.float16.width == 16
#guard FloatFormat.bfloat16.width == 16
#guard FloatFormat.e4m3fn.width == 8
#guard FloatFormat.e4m3fnuz.width == 8
#guard FloatFormat.e5m2.width == 8
#guard FloatFormat.e5m2fnuz.width == 8

#guard FloatFormat.all.all fun f =>
  FloatFormat.ofName? f.name == some f &&
  FloatFormat.ofDType? f.name.toLower == some f &&
  FloatFormat.ofDType? f.name.toLower 2 == none

#guard FloatFormat.ofName? "Float" == none
#guard FloatFormat.ofName? "Float8_e4m3fn" == some .e4m3fn
#guard FloatFormat.ofDType? "bfloat16" 1 == some .bfloat16
#guard FloatFormat.ofDType? "float8_e5m2fnuz" == some .e5m2fnuz
#guard FloatFormat.ofDType? "Float32" == none

private def decode (f : FloatFormat) (bits : Nat) : FloatNumber :=
  (ScalarFloat.ofBits f bits).value

#guard decode .float64 0 == .finite 0
#guard decode .float64 0x8000000000000000 == .negativeZero
#guard decode .float32 0xbfc00000 == .finite (-3/2)
#guard decode .float16 0x7c00 == .infinity false
#guard decode .bfloat16 0xff80 == .infinity true
#guard decode .float64 0x7ff0000000000001 == .nan
#guard decode .float32 0xffc00000 == .nan

-- Denormals and the first normal binade.
#guard decode .float64 1 == .finite (1 / 2^1074)
#guard decode .float32 1 == .finite (1 / 2^149)
#guard decode .float16 1 == .finite (1 / 2^24)
#guard decode .bfloat16 1 == .finite (1 / 2^133)
#guard decode .float16 0x3ff == .finite (1023 / 2^24)
#guard decode .float16 0x400 == .finite (1 / 2^14)
#guard decode .float16 0x401 == .finite (1025 / 2^24)
#guard decode .float16 0x7bff == .finite 65504

-- The four byte formats do not share an interpretation of 0x7f or 0x80.
#guard decode .e4m3fn 1 == .finite (1 / 512)
#guard decode .e4m3fnuz 1 == .finite (1 / 1024)
#guard decode .e5m2 1 == .finite (1 / 65536)
#guard decode .e5m2fnuz 1 == .finite (1 / 131072)
#guard decode .e4m3fn 0x7e == .finite 448
#guard decode .e4m3fn 0x7f == .nan
#guard decode .e4m3fn 0xff == .nan
#guard decode .e4m3fn 0x80 == .negativeZero
#guard decode .e4m3fnuz 0x7f == .finite 240
#guard decode .e4m3fnuz 0x80 == .nan
#guard decode .e5m2 0x7b == .finite 57344
#guard decode .e5m2 0x7c == .infinity false
#guard decode .e5m2 0xfc == .infinity true
#guard decode .e5m2 0x7d == .nan
#guard decode .e5m2 0x80 == .negativeZero
#guard decode .e5m2fnuz 0x7f == .finite 57344
#guard decode .e5m2fnuz 0x80 == .nan
#guard decode .e5m2fnuz 0xff == .finite (-57344)

#guard (decode .float64 0x8000000000000000).toBool == false
#guard (decode .float16 1).toBool
#guard (decode .float16 0x7e00).toBool
#guard (decode .float16 0xc180).truncate? == some (-2)
#guard (decode .float16 0xb800).truncate? == some 0
#guard (decode .float16 0x8000).truncate? == some 0
#guard (decode .float16 0xfc00).truncate? == none
#guard (decode .float16 0x7e00).truncate? == none

end MojoGrimoireTest.Core.Float
