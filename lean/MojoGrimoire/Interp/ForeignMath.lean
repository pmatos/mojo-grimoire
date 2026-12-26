import MojoGrimoire.Core.ForeignMath
import MojoGrimoire.Interp.ForeignResult

/-!
C functions on floating-point numbers (#2086): those with one exact result
(`MojoGrimoire.Core.foreignFloatFunctions`). A name with an `f` at its end is
that of the function on `Float32`.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- The functions besides those of one or two numbers. -/
def otherFloatFunctions : List Name :=
  ["pow", "hypot", "ldexp", "scalbn", "frexp", "modf", "lround", "llround", "lrint", "llrint", "isnan", "isinf", "finite"]

/-- The function that `f` names, for which format, if it is one of this file. -/
def floatFunction? (f : Name) : Option (Name × FloatFormat) :=
  let known (g : Name) : Bool :=
    (foreignFloatFunctions.lookup g).isSome || (foreignFloatPairs.lookup g).isSome || otherFloatFunctions.contains g
  let short := (f.dropEnd 1).toString
  if known f then some (f, .float64)
  else if f.endsWith "f" && known short then some (short, .float32)
  else none

/-- The exponent of two of the magnitude of `q`, which is not 0, for a fraction
from 1/2 on and below 1. -/
def binaryExponent (q : Rat) : Int :=
  let q := if q < 0 then -q else q
  let guess : Int := (q.num.natAbs.log2 : Int) - q.den.log2
  if decide ((2 : Rat) ^ guess ≤ q) then guess + 1 else guess

/-- Runs the function `f` of `floatFunction?` on the floating-point numbers `floats`, of the format
`fmt`, and the other numbers `words`. -/
def runOnFloats (f : Name) (fmt : FloatFormat) (floats words : List Number) : EvalM ForeignResult := do
  let outside {α : Type} : EvalM α := throw (.outside s!"a call of the C function `{f}` of this form")
  let one (x : FloatNumber) : ForeignResult := [.float (.round fmt x)]
  let whole (n : FloatNumber) : EvalM ForeignResult := match n with
    | .finite q => if (ScalarInt.ofInt .int64 q.floor).toInt == q.floor then pure (given .int64 q.floor) else outside
    | .negativeZero => pure (given .int64 0)
    | _ => outside
  let .float x :: rest := floats | outside
  if x.format != fmt then outside
  if let some g := foreignFloatFunctions.lookup f then
    if f == "sqrt" && x.negative && x.value.toBool && !x.value.isNaN then noteError domainError
    return one (g x.value)
  if let some g := foreignFloatPairs.lookup f then
    let .float y :: _ := rest | outside
    if y.format != fmt then outside
    -- C does not say which of 0 and -0 is larger.
    if (f == "fmax" || f == "fmin") && !x.value.toBool && !y.value.toBool && x.negative != y.negative then outside
    return one (g x.value y.value)
  match f, rest, words with
  | "pow", .float y :: _, _ | "hypot", .float y :: _, _ =>
    if y.format != fmt then outside
    let some (z, e) := if f == "pow" then x.foreignPower? y else x.foreignHypotenuse? y
      | throw (.outside s!"a call of `{f}` whose last digit the library chooses")
    if let some e := e then noteError e
    return [.float z]
  | "ldexp", _, .int e :: _ | "scalbn", _, .int e :: _ =>
    if e.kind.width < 32 then outside
    return [.float (x.timesPower (ScalarInt.ofInt .int32 e.toInt).toInt)]
  | "frexp", _, .int to :: _ =>
    let (y, e) := match x.value with
      | .finite q => if q == 0 then (x, 0) else (x.timesPower (-(binaryExponent q)), binaryExponent q)
      | _ => (x, 0)
    writeMemory (to.toInt % 2 ^ 64).toNat ⟨((lowDigits 256 4 (e % 2 ^ 32).toNat).map UInt8.ofNat).toArray⟩
    return [.float y]
  | "modf", _, .int to :: _ =>
    let (front, rest) := if x.value.isInfinite then (x.value, .zero x.negative) else
      (x.value.trunc, x.value.truncatedRemainder (.finite 1))
    let size := if fmt == .float32 then 4 else 8
    let bits := (ScalarFloat.round fmt front).bits.toNat
    writeMemory (to.toInt % 2 ^ 64).toNat ⟨((lowDigits 256 size bits).map UInt8.ofNat).toArray⟩
    return one rest
  | "lround", _, _ | "llround", _, _ => whole x.value.nearestAway
  | "lrint", _, _ | "llrint", _, _ => whole x.value.nearest
  | "isnan", _, _ => return given .int32 (if x.value.isNaN then 1 else 0)
  | "isinf", _, _ => return given .int32 (if x.value.isInfinite then (if x.negative then -1 else 1) else 0)
  | "finite", _, _ => return given .int32 (if x.value.isNaN || x.value.isInfinite then 0 else 1)
  | _, _, _ => outside

end MojoGrimoire.Interp
