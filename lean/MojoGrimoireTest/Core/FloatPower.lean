import MojoGrimoire.Core.FloatPower
import MojoGrimoire.Core.FloatPrint

/-!
Numerical power tests (#1028), including the rounding of ordinary
literal operands, the logarithm branch and the signed integer cutoff.
-/

namespace MojoGrimoireTest.Core.FloatPower

open MojoGrimoire.Core

-- Square roots of 7/4 and the least positive subnormal in each format.
private def roots : List (FloatFormat × String × Nat) :=
  [(.float64, "1.3228756555322954", 0x1e60000000000064),
   (.float32, "1.3228756", 0x1a3504f0),
   (.float16, "1.3232422", 0xbfb),
   (.bfloat16, "1.3203125", 0x1e47)]

private def supported := roots.map Prod.fst

#guard supported == FloatFormat.all.filter (·.width >= 16)

private def power (f : FloatFormat) (x y : FloatNumber) : Option FloatNumber :=
  let store := ScalarFloat.round f
  ((store x).powFloat? (store y)).map ScalarFloat.value

private def literalPower (x : ScalarFloat) (y : Rat) : Option ScalarFloat :=
  x.powFloat? (ScalarFloat.ofLiteral x.format (.finite y))

-- A literal integer exponent has Int precision, while a floating
-- literal takes the precision of the base. A floating literal base
-- materializes at Float64 before a power, even with integer exponents.
private def tenth := (FloatNumber.finite (1/10)).literalPlus
#guard (tenth.powInt (ScalarInt.ofInt .int 2)).render == "0.010000000000000002"
#guard (literalPower tenth 2).map ScalarFloat.render == some "0.010000000000000002"
#guard (literalPower (ScalarFloat.ofLiteral .float16 (.finite (1/10))) 2).map ScalarFloat.render ==
  some "0.009994507"
#guard (literalPower (FloatNumber.finite (5/2)).literalPlus (1/2)).map ScalarFloat.render ==
  some "1.5811388300841898"
#guard [(FloatFormat.float16, 2049), (.float32, 16777217), (.float64, 9007199254740993)].all
    fun (f, n) =>
  let x := ScalarFloat.ofInt f (-1)
  (x.powInt (ScalarInt.ofInt .int n)).value == .finite (-1) &&
  (literalPower x n).map ScalarFloat.value == some (.finite 1)
#guard ((ScalarFloat.ofInt .float64 2).powInt (ScalarInt.ofInt .int (2^64-1))).value ==
  .finite (1/2)

-- Both the base and the exponent can round up to the least subnormal.
private def tinyBase := (FloatNumber.finite (4 / 10^324)).literalPlus
#guard (tinyBase.powInt (ScalarInt.ofInt .int 1)).render == "5e-324"
#guard (literalPower tinyBase 1).map ScalarFloat.render == some "5e-324"
#guard (literalPower tinyBase (1/2)).map ScalarFloat.render == some "2.222758749485127e-162"
#guard ([(.float64, 4 / 10^324), (.float32, 1 / 10^45),
    (.float16, 4 / 10^8)] : List (FloatFormat × Rat)).all fun (f, y) =>
  let zero := ScalarFloat.ofInt f 0
  (literalPower zero y).map ScalarFloat.value == some (.finite 0) &&
  (literalPower zero (-y)).map ScalarFloat.value == some (.infinity false)
#guard ([1 / 10^325, -1 / 10^325] : List Rat).all fun y =>
  (literalPower (ScalarFloat.ofInt .float64 0) y).map ScalarFloat.value == some (.finite 1)

-- At the other end, the exponent can round to NaN or infinity.
#guard ([35 * 10^37, 4 * 10^38, 10^40] : List Rat).map
    (fun y => (literalPower (ScalarFloat.ofInt .float32 (-1)) y).map ScalarFloat.value) ==
  [some .nan, some .nan, some (.finite 1)]

-- Mismatched formats and floating byte exponents have no numeric rule.
#guard ((ScalarFloat.ofInt .float64 2).powFloat? (ScalarFloat.ofInt .float32 2)).isNone
#guard (FloatFormat.all.filter (·.width == 8)).all fun f =>
  (power f (.finite 2) (.finite 2)).isNone

-- Both a fractional power and an exponent close to zero use the stored
-- precision for the logarithm and the subsequent product.
#guard roots.all fun (f, text, bits) =>
  let x := ScalarFloat.ofLiteral f (.finite (7/4))
  let tiny := ScalarFloat.ofBits f 1
  (literalPower x (1/2)).map ScalarFloat.render == some text &&
  (literalPower tiny (1/2)).map (·.bits.toNat) == some bits &&
  ((ScalarFloat.ofInt f 0).powFloat? tiny).map ScalarFloat.value == some (.finite 0)
#guard supported.all fun f =>
  let x := ScalarFloat.ofInt f 0
  let tiny := f.pack true 1
  (x.powFloat? tiny).map ScalarFloat.value == some (.infinity false)

-- Separate rounding and the contracted low correction differ in the
-- last bit. Neither path depends on the host's arithmetic.
private def near := ScalarFloat.round .float64 (.finite (20895/8003))
private def half := ScalarFloat.round .float64 (.finite (1/2))
#guard (near.powFloat? half (fuseCorrection := false)).map (·.bits.toNat) ==
  some 0x3ff9da6d182ae49f
#guard (near.powFloat? half (fuseCorrection := true)).map (·.bits.toNat) ==
  some 0x3ff9da6d182ae49e

-- Dynamic arithmetic can preserve a first power but flush its
-- reciprocal. The sign test at a negative subnormal is independent.
private def tiny := ScalarFloat.ofBits .bfloat16 64
private def big := ScalarFloat.ofBits .bfloat16 0x7f00
private def one := ScalarFloat.ofInt .bfloat16 1
private def root := ScalarFloat.ofLiteral .bfloat16 (.finite (1/2))
#guard tiny.powFloat? one .preserveFirst == some tiny
#guard (big.powFloat? (one.unary true) .preserveFirst).map ScalarFloat.value == some (.finite 0)
#guard ((tiny.unary true).powFloat? root .widened).map ScalarFloat.value == some .nan
#guard ((tiny.unary true).powFloat? root .widened (flushSignTest := true)).map ScalarFloat.value ==
  some (.infinity false)

-- The magnitude cutoff is strict even on the negative side.
private def adjacent := ScalarFloat.ofBits .float64 0x3ff0000000000001
#guard (literalPower adjacent (2^31)).map (·.bits.toNat) == some 0x3ff0000080000200
#guard (literalPower adjacent (-(2^31))).map (·.bits.toNat) == some 0x3fefffff00000400

private def cutoff := ScalarFloat.ofLiteral .float64 (.finite 1.0000000001)
#guard ([2147483647, -2147483647] : List Int).all fun n =>
  literalPower cutoff n == some (cutoff.powInt (ScalarInt.ofInt .int n))
#guard (literalPower cutoff 2147483648).map ScalarFloat.render == some "1.239549965332011"
#guard (cutoff.powInt (ScalarInt.ofInt .int 2147483648)).render == "1.2395499643762953"
#guard (literalPower cutoff (-2147483648)).map ScalarFloat.render == some "0.8067444056054263"
#guard (cutoff.powInt (ScalarInt.ofInt .int (-2147483648))).render == "0.806744406227441"

-- Very large odd exponents are still representable in Float64.
#guard ([2^31+1, 2^53-1] : List Int).all fun n =>
  let p := power .float64
  p .negativeZero (.finite n) == some .negativeZero &&
  p .negativeZero (.finite (-n)) == some (.infinity true) &&
  p (.finite (-1)) (.finite n) == some (.finite (-1)) &&
  p (.infinity true) (.finite (-n)) == some .negativeZero
#guard power .float64 .negativeZero (.finite (2^53)) == some (.finite 0)

#guard supported.all fun f =>
  let p := power f
  p (.finite (-2)) (.finite (1/2)) == some .nan &&
  p .negativeZero (.finite (1/2)) == some (.finite 0) &&
  p .negativeZero (.finite (-1/2)) == some (.infinity false) &&
  p .negativeZero (.finite (-1)) == some (.infinity true) &&
  p .negativeZero (.finite 3) == some .negativeZero &&
  p (.infinity true) (.finite (-1)) == some .negativeZero &&
  p (.infinity true) (.finite (-1/2)) == some .nan

#guard supported.all fun f =>
  let p := power f
  p (.finite (-1)) (.infinity false) == some (.finite 1) &&
  p (.finite 1) (.infinity true) == some (.finite 1) &&
  p (.finite (1/4)) (.infinity false) == some (.finite 0) &&
  p (.finite (1/4)) (.infinity true) == some (.infinity false) &&
  p .nan (.infinity true) == some .nan &&
  p .nan (.finite 0) == some (.finite 1) &&
  p .nan (.finite 1) == some .nan &&
  p .nan (.finite (1/2)) == some (.infinity false) &&
  p .nan .nan == some (.infinity false) &&
  p (.finite 1) .nan == some (.infinity false) &&
  p (.finite (-1)) .nan == some .nan

end MojoGrimoireTest.Core.FloatPower
