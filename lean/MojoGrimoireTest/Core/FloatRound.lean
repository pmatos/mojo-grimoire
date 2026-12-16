import MojoGrimoire.Core.FloatRound

/-!
Numbers at the precision and range boundaries of each format (#1028).
In particular, the same source magnitude can have three different results
from a floating literal, an integer literal and an already typed operand.
-/

namespace MojoGrimoireTest.Core.FloatRound

open MojoGrimoire.Core

private def rounded (f : FloatFormat) (x : Rat) : FloatNumber :=
  (ScalarFloat.round f (.finite x)).value

private def literal (f : FloatFormat) (x : Rat) : FloatNumber :=
  (ScalarFloat.ofLiteral f (.finite x)).value

-- Halfway between successive normals. The direction alternates with parity.
#guard FloatFormat.all.all fun f =>
  let gap : Rat := 1 / f.hiddenBit
  rounded f (1 + gap/2) == .finite 1 &&
  rounded f (1 + 3*gap/2) == .finite (1 + 2*gap) &&
  rounded f (-1 - 3*gap/2) == .finite (-1 - 2*gap) &&
  literal f (1 + gap/2 + gap/100) == .finite (1 + gap)

-- The subnormal spacing stays constant up to the smallest normal.
#guard FloatFormat.all.all fun f =>
  let tiny : Rat := 1 / 2^(f.bias - 1 + f.fractionBits)
  let normal : Rat := tiny * f.hiddenBit
  rounded f (tiny/2) == .finite 0 &&
  rounded f (7*tiny/8) == .finite tiny &&
  literal f (7*tiny/8) == .finite tiny &&
  literal f tiny == .finite tiny &&
  literal f (3*tiny/2) == .finite (2*tiny) &&
  literal f (5*tiny/2) == .finite (2*tiny) &&
  rounded f (normal - tiny/2) == .finite normal &&
  rounded f (normal + tiny/2) == .finite normal

-- Check both sides of the very first tie and the carry into the first
-- normal. A negative nonzero literal keeps its sign even at magnitude
-- zero. In FNUZ that encoding means NaN, while negative zero itself is zero.
#guard FloatFormat.all.all fun f =>
  let half : Rat := 1 / 2^(f.bias + f.fractionBits)
  let delta := half / 2^50
  let cases : List (Rat × Nat) :=
    [(half - delta, 0), (half, 0), (half + delta, 1),
     (2*half, 1), (3*half, 2), (5*half, 2),
     ((2*f.hiddenBit - 1)*half, f.hiddenBit), (2*f.hiddenBit*half, f.hiddenBit)]
  (ScalarFloat.ofLiteral f (.finite 0)).bits.toNat == 0 &&
  (ScalarFloat.ofLiteral f .negativeZero).bits.toNat == (if f.unsignedZero then 0 else f.signBit) &&
  cases.all fun (value, bits) =>
    let negative := if bits == 0 && f.unsignedZero then 0 else f.signBit + bits
    (ScalarFloat.round f (.finite value)).bits.toNat == bits &&
    (ScalarFloat.round f (.finite (-value))).bits.toNat == negative &&
    (ScalarFloat.ofLiteral f (.finite value)).bits.toNat == bits &&
    (ScalarFloat.ofLiteral f (.finite (-value))).bits.toNat == f.signBit + bits

#guard rounded .float16 (-1 / 2^25) == .negativeZero
#guard rounded .e4m3fnuz (-1 / 2^11) == .finite 0
#guard literal .e4m3fnuz (-1 / 2^11) == .nan
#guard literal .e5m2fnuz (-1 / 2^18) == .nan
#guard (ScalarFloat.ofLiteral .e4m3fnuz .negativeZero).value == .finite 0
#guard (ScalarFloat.ofLiteral .float16 .negativeZero).value == .negativeZero

-- Rounding can carry into the next binade or the all-ones exponent.
#guard rounded .float16 (2 - 1/4096) == .finite 2
#guard literal .float16 65519 == .finite 65504
#guard literal .float16 65520 == .infinity false
#guard literal .float16 65536 == .infinity false
#guard literal .float16 66000 == .nan
#guard literal .float16 70000 == .nan
#guard literal .float16 (-1000000) == .infinity true
#guard rounded .float16 70000 == .infinity false
#guard (ScalarFloat.ofIntLiteral .float16 70000).value == .infinity false
#guard (ScalarFloat.ofInt .float16 70000).value == .infinity false

#guard literal .e4m3fn 464 == .finite 448
#guard literal .e4m3fn 480 == .nan
#guard literal .e4m3fn 700 == .finite 256
#guard (ScalarFloat.ofIntLiteral .e4m3fn 700).value == .nan
#guard (ScalarFloat.ofInt .e4m3fn 700).value == .finite 448
#guard literal .e4m3fnuz 248 == .finite 128
#guard (ScalarFloat.ofIntLiteral .e4m3fnuz 248).value == .nan
#guard (ScalarFloat.ofInt .e4m3fnuz 248).value == .finite 240
#guard literal .e5m2fnuz 70000 == .finite 32768
#guard (ScalarFloat.ofIntLiteral .e5m2fnuz 70000).value == .nan
#guard (ScalarFloat.ofInt .e5m2fnuz 70000).value == .finite 57344
#guard (ScalarFloat.ofIntLiteral .e5m2 70000).value == .infinity false
#guard (ScalarFloat.ofInt .e5m2 (-70000)).value == .finite (-57344)
#guard (ScalarFloat.ofInt .float32 (2^62 + 2^38 + 1)).value == .finite (2^62 + 2^39)
#guard (ScalarFloat.ofInt .float64 (2^62 + 2^9 + 1)).value == .finite (2^62 + 2^10)

-- An unmaterialized integer may exceed every integer scalar's width.
#guard (ScalarFloat.ofIntLiteral .float64 (2^64 + 1)).value == .finite (2^64)
#guard (ScalarFloat.ofIntLiteral .float32 (2^80 + 2^56 + 1)).value == .finite (2^80 + 2^57)
#guard (ScalarFloat.ofIntLiteral .float64 (2^1024)).value == .infinity false

-- A decimal exponent must not require building an enormous power of ten.
#guard (ScalarFloat.ofDecimal .float64 false 2 308).value == .nan
#guard (ScalarFloat.ofDecimal .float64 false 1 309).value == .infinity false
#guard (ScalarFloat.ofDecimal .float64 false 1 (-324)).value == .finite 0
#guard (ScalarFloat.ofDecimal .float64 false 25 (-325)).bits.toNat == 1
#guard (ScalarFloat.ofDecimal .float64 false 4 (-324)).bits.toNat == 1
#guard (ScalarFloat.ofDecimal .float64 false 5 (-324)).bits.toNat == 1
#guard (ScalarFloat.ofDecimal .float64 true 0 (10^80)).value == .negativeZero
#guard (ScalarFloat.ofDecimal .float64 true 9 (10^80)).value == .infinity true
#guard (ScalarFloat.ofDecimal .float64 true 9 (-(10^80))).value == .negativeZero
#guard (ScalarFloat.ofDecimal .e5m2fnuz true 9 (-(10^80))).value == .nan
#guard (ScalarFloat.ofDecimal .float64 false (10^1000) (-1000)).value == .finite 1

#guard FloatFormat.all.all fun f =>
  let convert := ScalarFloat.ofDecimal f
  (convert false 1 (10^80)).bits.toNat == f.topExponent &&
  (convert true 1 (10^80)).bits.toNat == f.signBit + f.topExponent &&
  (convert true 1 (-(10^80))).bits.toNat == f.signBit &&
  (convert true 0 (-(10^80))).bits.toNat == (if f.unsignedZero then 0 else f.signBit)

-- Conversion from a wider format uses its stored value. A cast to a byte
-- format goes through Float32, so a nearby value can land exactly on a tie.
private def via64 (f : FloatFormat) (x : Rat) : FloatNumber :=
  ((ScalarFloat.round .float64 (.finite x)).cast f).value

#guard via64 .float16 (1 + 1/2048 + 1/2^52) == .finite (1 + 1/1024)
#guard via64 .float16 70000 == .infinity false
#guard via64 .e4m3fn 700 == .finite 448
#guard via64 .e4m3fn (1 + 1/16 + 1/2^52) == .finite 1
#guard literal .e4m3fn (1 + 1/16 + 1/2^52) == .finite (1 + 1/8)
#guard via64 .e5m2 (1 + 1/8 + 1/2^52) == .finite 1
#guard via64 .e4m3fnuz (-1/2^20) == .finite 0

#guard ((ScalarFloat.ofBits .float32 0xff800000).cast .e5m2).value == .finite (-57344)
#guard ((ScalarFloat.ofBits .float32 0x7f800000).cast .e4m3fn).value == .finite 448
#guard ((ScalarFloat.ofBits .float32 0xff800000).cast .e4m3fnuz).value == .finite (-240)
#guard via64 .e5m2fnuz 70000 == .finite 57344
#guard ((ScalarFloat.ofBits .float32 0x7fffffff).cast .e5m2fnuz).value == .nan
#guard ((ScalarFloat.ofBits .float32 0xff800000).cast .float16).value == .infinity true
#guard ((ScalarFloat.ofBits .float64 0xfff0000000000001).cast .float16).bits.toNat == 0xfe00
#guard ((ScalarFloat.ofBits .float64 0xfff0000000000001).cast .e4m3fn).bits.toNat == 0x7f
#guard ((ScalarFloat.ofBits .bfloat16 0x7f81).cast .float32).bits.toNat == 0x7f810000
#guard ((ScalarFloat.ofBits .e5m2fnuz 0x80).cast .float16).bits.toNat == 0x7e00
#guard (ScalarFloat.ofLiteral .e4m3fn (.infinity true)).bits.toNat == 0xff
#guard (ScalarFloat.ofLiteral .float16 .nan).bits.toNat == 0x7fff

-- E5M2 keeps the high fraction bits without rounding the payload.
#guard ((ScalarFloat.ofBits .float64 0x7ffbffffffffffff).cast .e5m2
  (constantNaN := true)).bits.toNat == 0x7e
#guard ((ScalarFloat.ofBits .float64 0x7ffc000000000000).cast .e5m2
  (constantNaN := true)).bits.toNat == 0x7f

-- One NaN from every format, including signaling NaNs. Each row gives
-- all eight outputs in FloatFormat.all order, constant then run-time.
private def nanCasts (source : FloatFormat) (bits : Nat) (direct runtime : List Nat) : Bool :=
  let x := ScalarFloat.ofBits source bits
  let constant := FloatFormat.all.map fun f => (x.cast f (constantNaN := true)).bits.toNat
  let dynamic := FloatFormat.all.map fun f =>
    (if f == .bfloat16 then x.runtimeBFloat16 else x.cast f).bits.toNat
  constant == direct && dynamic == runtime

#guard nanCasts .float64 0xfff0000000000001
  [0xfff0000000000001, 0xffc00000, 0xfe00, 0xffc0, 0xff, 0x80, 0xfe, 0x80]
  [0xfff0000000000001, 0xffc00000, 0xfe00, 0xffc0, 0x7f, 0x80, 0x7f, 0x80]
#guard nanCasts .float32 0xffa00000
  [0xfffc000000000000, 0xffa00000, 0xff00, 0xffe0, 0xff, 0x80, 0xff, 0x80]
  [0xfffc000000000000, 0xffa00000, 0xff00, 0xffe0, 0x7f, 0x80, 0x7f, 0x80]
#guard nanCasts .float16 0xfd00
  [0xfffc000000000000, 0xffe00000, 0xfd00, 0xffe0, 0xff, 0x80, 0xff, 0x80]
  [0xfffc000000000000, 0xffe00000, 0xfd00, 0xffe0, 0x7f, 0x80, 0x7f, 0x80]
#guard nanCasts .bfloat16 0xff81
  [0xfff8200000000000, 0xffc10000, 0xfe08, 0xff81, 0xff, 0x80, 0xfe, 0x80]
  [0xfff8200000000000, 0xff810000, 0xfe08, 0xff81, 0x7f, 0x80, 0x7f, 0x80]
#guard nanCasts .e4m3fn 0xff
  [0xfffe000000000000, 0xfff00000, 0xff80, 0xfff0, 0xff, 0x80, 0xff, 0x80]
  [0xfff8000000000000, 0xffc00000, 0xfe00, 0xffc0, 0xff, 0x80, 0x7f, 0x80]
#guard nanCasts .e5m2 0xfd
  [0xfffc000000000000, 0xffe00000, 0xff00, 0xffe0, 0xff, 0x80, 0xfd, 0x80]
  [0xfff8000000000000, 0xffc00000, 0xfe00, 0xffc0, 0x7f, 0x80, 0xfd, 0x80]
#guard [FloatFormat.e4m3fnuz, .e5m2fnuz].all fun f =>
  nanCasts f 0x80
    [0x7ff8000000000000, 0x7fc00000, 0x7e00, 0x7fc0, 0xff, 0x80, 0x7e, 0x80]
    [0x7ff8000000000000, 0x7fc00000, 0x7e00, 0x7fc0, 0x7f, 0x80, 0x7f, 0x80]

-- Every byte pattern, including both zeros, both infinities and every NaN.
#guard [FloatFormat.e4m3fn, .e4m3fnuz, .e5m2, .e5m2fnuz].all fun f =>
  (List.range 256).all fun bits =>
    let x := ScalarFloat.ofBits f bits
    x.cast f == x && (ScalarFloat.round f x.value).value == x.value &&
    (x.cast .float32).value == x.value &&
    (x.value == .nan || x.value == .infinity true || x.value == .infinity false ||
      (x.cast .float16).cast f == x)

-- Distinct numeric paths observed on conversion to BFloat16. A stored
-- Float32 subnormal can be flushed at run time, while narrowing a Float64
-- can round first to Float32 without flushing the intermediate.
#guard (ScalarFloat.ofBits .float32 0x7fffff).runtimeBFloat16.bits.toNat == 0
#guard (ScalarFloat.ofBits .float32 0x807fffff).runtimeBFloat16.bits.toNat == 0x8000
#guard (ScalarFloat.ofBits .float32 0x800000).runtimeBFloat16.bits.toNat == 0x80
#guard ((ScalarFloat.ofBits .float32 0x7fffff).cast .bfloat16).bits.toNat == 0x80
#guard (ScalarFloat.ofBits .float64 0x7fffffffffffffff).runtimeBFloat16.bits.toNat == 0x7fc0
#guard (ScalarFloat.ofBits .float64 0xffffffffffffffff).runtimeBFloat16.bits.toNat == 0xffc0
#guard ((ScalarFloat.ofBits .float64 0xffffffffffffffff).cast .bfloat16
  (constantNaN := true)).bits.toNat == 0xffff
#guard (ScalarFloat.ofBits .float32 0x7fffffff).runtimeBFloat16.bits.toNat == 0x7fff
#guard (ScalarFloat.ofBits .float64 4003700068732370945).runtimeBFloat16.bits.toNat == 0
#guard ((ScalarFloat.ofBits .float64 4003700068732370945).cast .bfloat16).bits.toNat == 1
#guard (ScalarFloat.ofBits .float64 4010455468173426687).runtimeBFloat16.bits.toNat == 2

-- A conversion to a scalar integer requires both an available conversion
-- and a representable truncated value.
#guard (ScalarFloat.ofDecimal .float64 true 12875 (-2)).toIntIfFits? .int8 ==
  some (ScalarInt.ofInt .int8 (-128))
#guard (ScalarFloat.ofDecimal .float32 false 255125 (-3)).toIntIfFits? .uint8 ==
  some (ScalarInt.ofInt .uint8 255)
#guard [IntKind.uint, .uint8, .uint16, .uint32, .uint64].all fun k =>
  (ScalarFloat.ofDecimal .float16 true 5 (-1)).toIntIfFits? k == some (ScalarInt.ofInt k 0)
#guard (ScalarFloat.ofInt .float64 256).toIntIfFits? .uint8 == none
#guard (ScalarFloat.ofInt .float16 (-1)).toIntIfFits? .uint8 == none
#guard (ScalarFloat.ofInt .e5m2 1).toIntIfFits? .int == none
#guard (ScalarFloat.ofBits .float32 0x7fc00000).toIntIfFits? .int == none
#guard (ScalarFloat.ofInt .float64 (2^64)).toIntIfFits? .uint64 == none
#guard (ScalarFloat.ofInt .float64 (2^64 - 2048)).toIntIfFits? .uint64 ==
  some (ScalarInt.ofInt .uint64 (2^64 - 2048))

-- An integer one unit above a BFloat16 midpoint can first round onto
-- the midpoint in Float32 precision when converted at run time.
#guard (ScalarFloat.ofInt .bfloat16 33685505).bits.toNat == 19457
#guard (ScalarFloat.ofRuntimeInt .bfloat16 (ScalarInt.ofInt .int 33685505)).bits.toNat == 19456
#guard (ScalarFloat.ofRuntimeInt .bfloat16 (ScalarInt.ofInt .uint 33685505)).bits.toNat == 19456
#guard (ScalarFloat.ofRuntimeInt .float32 (ScalarInt.ofInt .int (2^62 + 2^38 + 1))).value ==
  .finite (2^62 + 2^39)
#guard (ScalarFloat.ofRuntimeInt .e4m3fn (ScalarInt.ofInt .uint16 700)).value == .finite 448

end MojoGrimoireTest.Core.FloatRound
