import MojoGrimoire.Core.FloatOps

/-!
Integer powers of floating-point values (#1028). The exponent is a
scalar integer of its own type. The intermediate products stay at
the base precision. Direct and widened arithmetic are separate choices,
independent of how a source expression selects between them.
-/

namespace MojoGrimoire.Core

/-- Direct rounding, or arithmetic through Float32 for BFloat16 and the
byte formats. The widened path can also keep an unmodified BFloat16
first power before any reciprocal. -/
inductive FloatPowerMode where
  | direct
  | widened
  | preserveFirst
  deriving DecidableEq, Repr

/-- Convert the result of a power step. A widened byte result saturates
on conversion back. Widened BFloat16 conversion flushes subnormals. -/
def FloatPowerMode.round (mode : FloatPowerMode) (f : FloatFormat) (v : FloatNumber) : ScalarFloat :=
  if mode != .direct && f.width == 8 then
    (ScalarFloat.round .float32 v).cast f
  else if mode != .direct && f == .bfloat16 then
    (ScalarFloat.round .float32 v).runtimeBFloat16
  else ScalarFloat.round f v

/-- Start with one. Read the exponent magnitude from its lowest bit,
multiplying by the current power for each set bit and squaring between
bits. A negative exponent takes the reciprocal of the final rounded
value. Even the signed minimum and the unsigned maximum need at most
64 bits, with no power of unbounded magnitude formed along the way. -/
def ScalarFloat.powInt (x : ScalarFloat) (exponent : ScalarInt)
    (mode : FloatPowerMode := .direct) : ScalarFloat := Id.run do
  let n := exponent.toInt
  let magnitude := n.natAbs
  let mut result := ScalarFloat.ofInt x.format 1
  if magnitude == 0 then return result
  if mode == .preserveFirst && x.format == .bfloat16 && magnitude == 1 then
    result := x
  else
    let last := magnitude.log2
    let mut factor := x.value
    for i in [:last + 1] do
      if magnitude.testBit i then
        result := mode.round x.format (result.value.mul factor)
      if i < last then
        factor := (mode.round x.format (factor.mul factor)).value
  if n < 0 then return mode.round x.format ((FloatNumber.finite 1).div result.value)
  return result

end MojoGrimoire.Core
