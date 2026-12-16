import MojoGrimoire.Core.FloatPowerInt

/-!
Test integer exponents on the eight ordinary floating-point formats.
The reciprocal follows the rounded positive power, even at overflow.
-/

namespace MojoGrimoireTest.Core.FloatPowerInt

open MojoGrimoire.Core

private def expInt (n : Int) := ScalarInt.ofInt .int n

private def power (f : FloatFormat) (x : Rat) (n : Int) : FloatNumber :=
  ((ScalarFloat.round f (.finite x)).powInt (expInt n)).value

#guard FloatFormat.all.eraseDups.length == 8
#guard FloatFormat.all.all fun f =>
  power f (-2) 0 == .finite 1 && power f (-2) 1 == .finite (-2) &&
  power f (-2) 2 == .finite 4 && power f (-2) 3 == .finite (-8) &&
  power f (-2) (-3) == .finite (-1/8)

-- Byte precision affects every intermediate product, including the square.
#guard power .e4m3fn (5/2) 3 == .finite 15
#guard power .e5m2 (5/2) 3 == .finite 16
#guard power .e4m3fnuz (5/2) (-1) == .finite (13/32)
#guard power .e5m2fnuz (5/2) (-1) == .finite (3/8)
#guard power .float64 (1/10) 2 == (ScalarFloat.ofBits .float64 0x3f847ae147ae147c).value
#guard power .float16 2 (-15) == .finite (1/32768)
#guard power .float16 2 (-16) == .finite 0
#guard power .float32 2 (-128) == .finite 0
#guard power .float64 2 (-1024) == .finite 0
#guard power .float64 (-2) (-1025) == .negativeZero

-- The full unsigned range and signed minimum must take only a bounded
-- number of squarings. The base type does not narrow the exponent.
#guard IntKind.all.all fun k =>
  let x := ScalarFloat.ofInt .float64 (-1)
  let y := ScalarInt.ofInt k (-1)
  (x.powInt y).value == .finite (-1)
#guard (ScalarFloat.ofInt .float64 2).powInt (ScalarInt.ofInt .int64 (-(2^63))) ==
  ScalarFloat.ofInt .float64 0
#guard ((ScalarFloat.ofInt .float64 (-2)).powInt (ScalarInt.ofInt .uint64 (2^64-1))).value ==
  .infinity true
#guard power .float16 (-1) 2049 == .finite (-1)
#guard power .float32 (-1) 16777217 == .finite (-1)
#guard power .float64 (-1) 9007199254740993 == .finite (-1)

#guard [FloatFormat.float64, .float32, .float16, .bfloat16, .e5m2].all fun f =>
  let z := ScalarFloat.round f .negativeZero
  let i := ScalarFloat.round f (.infinity true)
  let n := ScalarFloat.round f .nan
  (z.powInt (expInt 3)).value == .negativeZero &&
  (z.powInt (expInt 2)).value == .finite 0 &&
  (z.powInt (expInt (-3))).value == .infinity true &&
  (z.powInt (expInt (-2))).value == .infinity false &&
  (i.powInt (expInt (-1))).value == .negativeZero &&
  (i.powInt (expInt 0)).value == .finite 1 &&
  (n.powInt (expInt 0)).value == .finite 1 &&
  (n.powInt (expInt 1)).value == .nan

-- A fourth power and a reciprocal can overflow at different steps.
#guard (FloatFormat.all.filter (·.width == 8)).all fun f =>
  let x := ScalarFloat.ofBits f f.maxFinite
  let z := ScalarFloat.ofInt f 0
  let overflow := if f.hasInfinity then FloatNumber.infinity false else .nan
  (x.powInt (expInt 4)).value == overflow &&
  (z.powInt (expInt (-1))).value == overflow &&
  x.powInt (expInt 4) .widened == x &&
  z.powInt (expInt (-1)) .widened == x

-- Widened byte products saturate before the reciprocal, even when the
-- first product multiplies an infinite operand by one.
private def large := ScalarFloat.ofBits .e5m2 0x7c
#guard (large.powInt (expInt 1) .widened).bits.toNat == 0x7b
#guard (large.powInt (expInt (-1)) .widened).bits.toNat == 1
#guard ((ScalarFloat.ofBits .e4m3fn 0x7e).powInt (expInt 2) .widened).bits.toNat == 0x7e
#guard ((ScalarFloat.ofBits .e4m3fn 0).powInt (expInt (-2)) .widened).bits.toNat == 0x7e

private def tiny := ScalarFloat.ofBits .bfloat16 64
#guard tiny.powInt (expInt 1) == tiny
#guard (tiny.powInt (expInt 1) .widened).value == .finite 0
#guard (tiny.powInt (expInt (-1))).bits.toNat == 0x7f00
#guard (tiny.powInt (expInt (-1)) .widened).value == .infinity false

-- A preserved first power can still have a widened reciprocal.
#guard tiny.powInt (expInt 1) .preserveFirst == tiny
#guard (tiny.powInt (expInt (-1)) .preserveFirst).bits.toNat == 0x7f00
private def big := ScalarFloat.ofBits .bfloat16 0x7f00
#guard big.powInt (expInt (-1)) == tiny
#guard (big.powInt (expInt (-1)) .preserveFirst).value == .finite 0
#guard (big.powInt (expInt (-1)) .widened).value == .finite 0

end MojoGrimoireTest.Core.FloatPowerInt
