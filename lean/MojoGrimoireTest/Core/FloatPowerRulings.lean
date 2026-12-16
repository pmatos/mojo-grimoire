import MojoGrimoire.Core.FloatPower
import MojoGrimoire.Core.FloatPrint

/-!
Numerical controls for the provisional power rulings of #1028. The
disputed expressions use the default power operations. Compare their
results with the independently written calculations on Mojo
1.4.0.dev2026121305, including the stable widened byte controls.
-/

namespace MojoGrimoireTest.Core.FloatPowerRulings

open MojoGrimoire.Core

-- D-0026. The decimal base and the local quotient give the same lane.
-- Compare the fractional power with exp(y * log(x)) and the observed
-- literal and local results. Separate rounding applies inside log.
private def base := ScalarFloat.ofDecimal .float64 false 2610895914032238 (-15)
private def half := ScalarFloat.ofDecimal .float64 false 5 (-1)

#guard base.bits.toNat == 0x4004e31d65a03a59
#guard FloatOp.div.evalStored? (ScalarFloat.ofIntLiteral .float64 20895)
    (ScalarFloat.ofLiteral .float64 (.finite 8003)) == some base
#guard
  let logarithm := FloatPower.logWide base
  let power := base.powFloat? half
  logarithm.bits.toNat == 0x3feeb5cefc0f4c1a &&
  power.map ScalarFloat.render == some "1.6158266967816315" &&
  (FloatOp.mul.evalStored? half logarithm).map FloatPower.expWide == power
#guard (base.powFloat? (ScalarFloat.ofDecimal .float64 false 15 (-1))).map ScalarFloat.render ==
  some "4.21875532041137"

-- D-0027. A local fourth power agrees with two explicit squarings.
-- Widened products from a loop saturate instead, as do the stable
-- local powers with exponent 17.
private def exponent (n : Int) := ScalarInt.ofInt .int n

private def bytePowers (f : FloatFormat) (maximum : Int) (overflow : String) : Bool :=
  let x := ScalarFloat.ofIntLiteral f maximum
  let zero := ScalarFloat.ofIntLiteral f 0
  let one := ScalarFloat.ofLiteral f (.finite 1)
  let fourth := x.powInt (exponent 4)
  let reciprocal := zero.powInt (exponent (-1))
  let squareTwice (mul : ScalarFloat → ScalarFloat → Option ScalarFloat) : Option ScalarFloat := do
    let square ← mul x x
    mul square square
  fourth.render == overflow && reciprocal.render == overflow &&
  squareTwice FloatOp.mul.evalStored? == some fourth &&
  FloatOp.div.evalStored? one zero == some reciprocal &&
  ([2, 3, 5] : List Int).all (fun n => (x.powInt (exponent n)).render == overflow) &&
  zero.powInt (exponent (-2)) == reciprocal &&
  (x.powInt (exponent (-2))).render == (if overflow == "inf" then "0.0" else "nan") &&
  x.powInt (exponent 4) .widened == x && zero.powInt (exponent (-1)) .widened == x &&
  squareTwice FloatOp.mul.evalRuntimeByte? == some x &&
  FloatOp.div.evalRuntimeByte? one zero == some x &&
  x.powInt (exponent (-17)) .widened == x.powInt (exponent (-1)) &&
  x.powInt (exponent 17) .widened == x && zero.powInt (exponent (-17)) .widened == x

#guard bytePowers .e4m3fn 448 "nan"
#guard bytePowers .e4m3fnuz 240 "nan"
#guard bytePowers .e5m2 57344 "inf"
#guard bytePowers .e5m2fnuz 57344 "nan"

-- D-0028. The two decimal inputs round to 2^-127 and 2^127.
private def small := ScalarFloat.ofDecimal .bfloat16 false 5877471754111438 (-54)
private def large := ScalarFloat.ofDecimal .bfloat16 false 17014118346046923 22
private def one := ScalarFloat.ofIntLiteral .bfloat16 1

#guard small.bits.toNat == 0x0040 && large.bits.toNat == 0x7f00
#guard small.render == "5.877472e-39" && large.render == "1.7014118e+38"
#guard [false, true].all fun negative =>
  let x := small.unary negative
  let y := large.unary negative
  x.powInt (exponent 1) == x && x.powInt (exponent 0) == one &&
  x.powInt (exponent (-1)) == y && y.powInt (exponent (-1)) == x &&
  x.powFloat? one == some x && x.powFloat? (one.unary true) == some y &&
  y.powFloat? (one.unary true) == some x &&
  FloatOp.mul.evalStored? x one == some x && FloatOp.div.evalStored? one x == some y &&
  FloatOp.div.evalStored? one y == some x

-- The negative subnormal compares below zero before a fractional power.
private def root := ScalarFloat.ofDecimal .bfloat16 false 5 (-1)
#guard FloatCmp.lt.evalStored? (small.unary true) (ScalarFloat.ofIntLiteral .bfloat16 0) == some true
#guard ((small.unary true).powFloat? root).map ScalarFloat.value == some .nan
#guard (small.powFloat? root).map ScalarFloat.render == some "7.792703e-20"
#guard one.powFloat? root == some one

end MojoGrimoireTest.Core.FloatPowerRulings
