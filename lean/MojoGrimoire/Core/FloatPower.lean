import MojoGrimoire.Core.FloatPowerExp
import MojoGrimoire.Core.FloatPowerInt

/-!
Scalar powers with floating-point exponents (#1028). The exponent is
already in the base format, including when a literal was converted to
that type. The integer calculation, logarithmic approximation and
exceptional cases below make no assumptions about host arithmetic.
-/

namespace MojoGrimoire.Core

/-- Exponentiate y times the logarithm of x. The logarithm and the
product are both stored at base precision before the next operation.
This matters even when logarithm and exponential use wider arithmetic. -/
def FloatPower.expLog (x : ScalarFloat) (y : FloatNumber) (mode : FloatPowerMode)
    (fuseCorrection : Bool) : ScalarFloat :=
  let narrow := fun (v : ScalarFloat) =>
    if v.format == x.format then v else mode.round x.format v.value
  let logarithm := narrow (logWide x fuseCorrection)
  let argument := mode.round x.format (y.mul logarithm.value)
  narrow (expWide argument)

/-- A floating exponent needs a matching format of at least 16 bits.
Integral exponents strictly between -2^31 and 2^31 use the integer
operation. For larger magnitudes, including infinity, take the power
of the absolute value and restore the sign for odd exponents.

A fractional exponent rules out negative bases. The sign comparison
can itself use a BFloat16 conversion that takes subnormals to zero.
The choice of this comparison and the contraction of the Float64
logarithm are independent of arithmetic at the base precision. -/
def ScalarFloat.powFloat? (x y : ScalarFloat) (mode : FloatPowerMode := .direct)
    (fuseCorrection : Bool := false) (flushSignTest : Bool := false) : Option ScalarFloat := do
  guard (x.format == y.format && x.format.width >= 16)
  let exponent := y.value
  let integer := exponent.truncate?
  if exponent.isInfinite || integer.any (fun n => FloatCmp.eq.eval exponent (.finite n)) then
    if let some n := integer then
      if n.natAbs < 2^31 then return x.powInt (ScalarInt.ofInt .int32 n) mode
    let magnitude := ScalarFloat.ofBits x.format x.magnitude
    let absolute := if magnitude.value.isNaN || magnitude.value == .finite 1 then magnitude
      else FloatPower.expLog magnitude exponent mode fuseCorrection
    if x.negative && integer.any (fun n => n % 2 == 1) then return absolute.unary true
    return absolute
  let signInput := if flushSignTest then FloatPowerMode.widened.round x.format x.value else x
  if FloatCmp.lt.eval signInput.value (.finite 0) then return x.format.nan false
  return FloatPower.expLog x exponent mode fuseCorrection

end MojoGrimoire.Core
