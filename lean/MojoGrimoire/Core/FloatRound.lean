import MojoGrimoire.Core.Float
import MojoGrimoire.Core.Integer

/-!
Rounding and numeric conversions (#1028). The three routes to a scalar are
observably different. For example, at `Float8_e4m3fn` the floating literal
700.0 gives 256, the integer literal 700 gives NaN, and a stored integer
or Float64 of that magnitude gives 448. Keep the routes distinct without
first rounding a literal to a host floating-point type.
-/

namespace MojoGrimoire.Core

/-- Round a nonnegative quotient with remainder r and positive divisor d.
At a tie, choose the even neighbour. -/
def nearestEven (q r d : Nat) : Nat :=
  let twice := 2 * r
  if twice > d || (twice == d && q % 2 == 1) then q + 1 else q

/-- Binary exponent of the magnitude of a nonzero rational. The difference
of the two integer logarithms is either exact or one too large. -/
def binaryExponent (q : Rat) : Int :=
  let n := q.num.natAbs
  let e := (n.log2 : Int) - q.den.log2
  if n <<< (-e).toNat < q.den <<< e.toNat then e - 1 else e

/-- Round the magnitude of a rational to a biased encoding. Carrying out of
the fraction increments the exponent. The sign bit's weight stands for any
result that needs an exponent wider than the field. The spacing in the
first normal binade applies all the way down to zero. When the biased
exponent is less than minus the number of fraction bits, the magnitude
is below half that spacing. The midpoint still goes through nearestEven. -/
def FloatFormat.roundedMagnitude (f : FloatFormat) (q : Rat) : Nat :=
  let e := binaryExponent q + f.bias
  if q == 0 || e < -(f.fractionBits : Int) then 0
  else if e >= 2 ^ f.exponentBits then f.signBit
  else
    let field := max 1 e.toNat
    let shift := (f.bias : Int) + f.fractionBits - field
    let n := q.num.natAbs <<< shift.toNat
    let d := q.den <<< (-shift).toNat
    let m := nearestEven (n / d) (n % d) d
    (field - 1) * f.hiddenBit + m

/-- Attach the sign to a magnitude encoding, including the sign bit alone
for a negative value that underflows during literal conversion. -/
def FloatFormat.pack (f : FloatFormat) (negative : Bool) (magnitude : Nat) : ScalarFloat :=
  ScalarFloat.ofBits f (if negative then f.signBit + magnitude else magnitude)

/-- The literal NaN uses the largest magnitude field in a signed-zero
format, and the negative-zero encoding in an unsigned-zero format. -/
def FloatFormat.nan (f : FloatFormat) (negative : Bool) : ScalarFloat :=
  if f.unsignedZero then ScalarFloat.ofBits f f.signBit
  else f.pack negative (f.signBit - 1)

/-- An overflowing magnitude becomes an infinity or NaN under ordinary
rounding, and the greatest finite magnitude in a saturating conversion. -/
def FloatFormat.overflow (f : FloatFormat) (negative saturate : Bool) : ScalarFloat :=
  if saturate then f.pack negative f.maxFinite
  else if f.hasInfinity then f.pack negative f.topExponent
  else f.nan negative

/-- Round once, to nearest with ties to even. Arithmetic results and
integer literals use ordinary rounding. A cast to a different byte
format saturates both overflowing finite values and infinities. -/
def ScalarFloat.round (f : FloatFormat) (x : FloatNumber) (saturate : Bool := false) : ScalarFloat :=
  match x with
  | .nan => f.nan false
  | .infinity negative => f.overflow negative saturate
  | .negativeZero => f.pack (!f.unsignedZero) 0
  | .finite q =>
    let m := f.roundedMagnitude q
    if m > f.maxFinite then f.overflow (q < 0) saturate
    else f.pack (q < 0 && (m != 0 || !f.unsignedZero)) m

/-- Floating literals can use the all-ones exponent with the rounded
fraction intact. Once the exponent itself no longer fits, the fraction
becomes zero. A negative nonzero literal keeps its sign on underflow. -/
def ScalarFloat.ofLiteral (f : FloatFormat) : FloatNumber → ScalarFloat
  | .finite q =>
    let m := f.roundedMagnitude q
    f.pack (q < 0) (if m >= f.signBit then f.topExponent else m)
  | other => round f other

/-- Materialize a signed decimal coefficient times ten to an integer power.
All exponents above 308 overflow even the largest exponent field. In the
other direction the coefficient has at most one more decimal digit than
its binary logarithm, so an exponent beyond that length plus 324 puts
the value below half the least subnormal. This bounds the allocation for
a power of ten by the coefficient's size, even for an enormous exponent. -/
def ScalarFloat.ofDecimal (f : FloatFormat) (negative : Bool) (coefficient : Nat)
    (exponent : Int) : ScalarFloat :=
  if coefficient == 0 then f.pack (negative && !f.unsignedZero) 0
  else if exponent > 308 then f.pack negative f.topExponent
  else if exponent < -(coefficient.log2 : Int) - 324 then f.pack negative 0
  else
    let n : Int := coefficient * 10 ^ exponent.toNat
    ofLiteral f (.finite (mkRat (if negative then -n else n) (10 ^ (-exponent).toNat)))

/-- An integer literal is converted directly from the mathematical integer. -/
def ScalarFloat.ofIntLiteral (f : FloatFormat) (n : Int) : ScalarFloat :=
  round f (.finite n)

/-- Convert a NaN to a different format. A constant cast aligns the high
bits of the fraction and sets the quiet bit wherever NaNs have payloads.
A format without infinities has a single NaN magnitude. In E4M3FN a
constant cast keeps the raw sign even from an unsigned-zero format.

At run time, a byte target takes its canonical NaN and a byte source
contributes no payload. Widening BFloat16 to Float32 then just appends
zeros. The run-time conversion to BFloat16 has its own rule below. -/
def ScalarFloat.castNaN (x : ScalarFloat) (f : FloatFormat) (constant : Bool) : ScalarFloat :=
  if !f.hasInfinity || (!constant && f.width == 8) then f.nan (constant && x.negative)
  else
    let payload := if !constant && x.format.width == 8 then 0
      else (x.magnitude % x.format.hiddenBit) * f.hiddenBit / x.format.hiddenBit
    let quiet := if !constant && x.format == .bfloat16 && f == .float32 then 0
      else f.hiddenBit / 2
    f.pack (x.negative && !x.format.unsignedZero) (f.topExponent + (payload ||| quiet))

/-- A stored value converted to a different byte format passes through
Float32 and saturates at the largest finite magnitude, including when
the source is infinite. Other numeric casts round to nearest directly.
Casting to the same format always preserves the original bits. Only a
NaN changing formats can distinguish the constant encoding here. -/
def ScalarFloat.cast (x : ScalarFloat) (f : FloatFormat)
    (constantNaN : Bool := false) : ScalarFloat :=
  if x.format == f then x
  else
    match x.value with
    | .nan => x.castNaN f constantNaN
    | number =>
      if f.width != 8 then round f number
      else
        let source := if x.format == .float64 then (round .float32 number).value else number
        round f source (saturate := true)

/-- Conversion of the mathematical value of an already typed integer. -/
def ScalarFloat.ofInt (f : FloatFormat) (n : Int) : ScalarFloat :=
  if f.width == 8 then (ofIntLiteral .float32 n).cast f else ofIntLiteral f n

/-- The run-time path to BFloat16, distinct from a direct numeric cast.
A Float64 rounds via Float32, with a canonical quiet NaN. A Float32
input instead flushes its subnormals to signed zero. The choice of
which conversion a source expression uses is separate from the two
numeric rules. -/
def ScalarFloat.runtimeBFloat16 (x : ScalarFloat) : ScalarFloat :=
  match x.format with
  | .float64 =>
    match x.value with
    | .nan => FloatFormat.bfloat16.pack x.negative 0x7fc0
    | number => round .bfloat16 (round .float32 number).value
  | .float32 =>
    if x.exponent == 0 then FloatFormat.bfloat16.pack x.negative 0
    else x.cast .bfloat16
  | _ => x.cast .bfloat16

/-- Conversion from a run-time integer to BFloat16 also rounds via
Float32. Read the source with its own width and signedness first. -/
def ScalarFloat.ofRuntimeInt (f : FloatFormat) (x : ScalarInt) : ScalarFloat :=
  if f == .bfloat16 then (ofInt .float32 x.toInt).cast f else ofInt f x.toInt

/-- The representable result of a scalar integer conversion. Byte floats
lack this direct conversion. This operation does not assign a result to
a non-finite value or to an integer outside the destination's range. -/
def ScalarFloat.toIntIfFits? (x : ScalarFloat) (kind : IntKind) : Option ScalarInt := do
  guard (x.format.width != 8)
  let n ← x.value.truncate?
  let result := ScalarInt.ofInt kind n
  guard (result.toInt == n)
  pure result

end MojoGrimoire.Core
