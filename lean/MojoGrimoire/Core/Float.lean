/-!
Binary floating-point values (#1028). The bits distinguish the different
NaNs of a format and keep the sign of a zero when the format has one.
Arithmetic can use the exact rational value of every finite encoding.
No operation depends on the host's floating-point precision or rounding.
-/

namespace MojoGrimoire.Core

/-- The ordinary numeric floating-point scalar types. -/
inductive FloatFormat where
  | float64
  | float32
  | float16
  | bfloat16
  | e4m3fn
  | e4m3fnuz
  | e5m2
  | e5m2fnuz
  deriving DecidableEq, Repr

/-- Number of bits in the stored fraction, excluding the implicit bit. -/
def FloatFormat.fractionBits : FloatFormat → Nat
  | .float64 => 52
  | .float32 => 23
  | .float16 => 10
  | .bfloat16 => 7
  | .e4m3fn | .e4m3fnuz => 3
  | .e5m2 | .e5m2fnuz => 2

/-- Number of bits in the biased exponent. -/
def FloatFormat.exponentBits : FloatFormat → Nat
  | .float64 => 11
  | .float32 | .bfloat16 => 8
  | .float16 | .e5m2 | .e5m2fnuz => 5
  | .e4m3fn | .e4m3fnuz => 4

/-- Bit width of a lane, including the sign. -/
def FloatFormat.width (f : FloatFormat) : Nat :=
  1 + f.exponentBits + f.fractionBits

/-- The short scalar spelling. -/
def FloatFormat.name : FloatFormat → String
  | .float64 => "Float64"
  | .float32 => "Float32"
  | .float16 => "Float16"
  | .bfloat16 => "BFloat16"
  | .e4m3fn => "Float8_e4m3fn"
  | .e4m3fnuz => "Float8_e4m3fnuz"
  | .e5m2 => "Float8_e5m2"
  | .e5m2fnuz => "Float8_e5m2fnuz"

/-- The numeric floating-point formats with a scalar spelling. -/
def FloatFormat.all : List FloatFormat :=
  [.float64, .float32, .float16, .bfloat16, .e4m3fn, .e4m3fnuz, .e5m2, .e5m2fnuz]

/-- The scalar type with the given short name. -/
def FloatFormat.ofName? (name : String) : Option FloatFormat :=
  all.find? (·.name == name)

/-- The type of `Scalar[DType.field]` or a one-lane `SIMD`. -/
def FloatFormat.ofDType? (field : String) (lanes : Nat := 1) : Option FloatFormat :=
  let fields := all.map fun f => (f.name.toLower, f)
  if lanes == 1 then fields.lookup field else none

/-- FNUZ uses the negative-zero encoding for its sole NaN. -/
def FloatFormat.unsignedZero : FloatFormat → Bool
  | .e4m3fnuz | .e5m2fnuz => true
  | _ => false

/-- Formats with infinities reserve the largest exponent for them and NaNs. -/
def FloatFormat.hasInfinity (f : FloatFormat) : Bool :=
  !f.unsignedZero && f != .e4m3fn

/-- Exponent field of the number one. -/
def FloatFormat.bias (f : FloatFormat) : Nat :=
  2 ^ (f.exponentBits - 1) - (if f.unsignedZero then 0 else 1)

/-- The bit contributed by the implicit one of a normal significand. -/
def FloatFormat.hiddenBit (f : FloatFormat) : Nat :=
  2 ^ f.fractionBits

/-- The weight of the sign bit in the unsigned encoding. -/
def FloatFormat.signBit (f : FloatFormat) : Nat :=
  2 ^ (f.width - 1)

/-- All exponent bits set, with a zero fraction and sign. -/
def FloatFormat.topExponent (f : FloatFormat) : Nat :=
  f.signBit - f.hiddenBit

/-- Greatest positive finite encoding. -/
def FloatFormat.maxFinite (f : FloatFormat) : Nat :=
  if f.hasInfinity then f.topExponent - 1
  else if f.unsignedZero then f.signBit - 1
  else f.signBit - 2

/-- The exact number of a literal or stored scalar. A rational zero is
positive. NaN payloads, when present, belong to the scalar's bits. -/
inductive FloatNumber where
  | finite (q : Rat)
  | negativeZero
  | infinity (negative : Bool)
  | nan
  deriving DecidableEq, Repr

/-- Both zeros are false, all other numbers including NaN are true. -/
def FloatNumber.toBool : FloatNumber → Bool
  | .finite q => q != 0
  | .negativeZero => false
  | .infinity _ | .nan => true

/-- The mathematical integer obtained by discarding a finite value's
fraction. Whether that integer fits a destination type is a separate test. -/
def FloatNumber.truncate? : FloatNumber → Option Int
  | .finite q => some (q.num.tdiv q.den)
  | .negativeZero => some 0
  | .infinity _ | .nan => none

/-- A floating-point lane holds exactly the bits of its format. -/
structure ScalarFloat where
  format : FloatFormat
  bits : BitVec format.width
  deriving DecidableEq, Repr

/-- Read the low bits as an encoding, without a numeric conversion. -/
def ScalarFloat.ofBits (f : FloatFormat) (bits : Nat) : ScalarFloat :=
  ⟨f, BitVec.ofNat f.width bits⟩

/-- Whether the sign bit is set. -/
def ScalarFloat.negative (x : ScalarFloat) : Bool :=
  x.bits.toNat >= x.format.signBit

/-- The exponent and fraction, without the sign bit. -/
def ScalarFloat.magnitude (x : ScalarFloat) : Nat :=
  x.bits.toNat % x.format.signBit

/-- The exponent field, before removing its bias. -/
def ScalarFloat.exponent (x : ScalarFloat) : Nat :=
  x.magnitude / x.format.hiddenBit

/-- The integer significand, with no implicit one for a subnormal. -/
def ScalarFloat.significand (x : ScalarFloat) : Nat :=
  let bit := x.format.hiddenBit
  x.magnitude % bit + (if x.exponent == 0 then 0 else bit)

/-- The power of two multiplying the integer significand. Subnormals
have the same scale as numbers in the first normal binade. -/
def ScalarFloat.scale (x : ScalarFloat) : Int :=
  (max 1 x.exponent : Nat) - (x.format.bias : Int) - x.format.fractionBits

/-- Recognize both zeros, infinities and NaNs without forming a rational.
Only finite nonzero encodings need a significand and scale. -/
def ScalarFloat.special? (x : ScalarFloat) : Option FloatNumber :=
  let f := x.format
  if x.magnitude == 0 then
    if !x.negative then some (.finite 0)
    else if f.unsignedZero then some .nan else some .negativeZero
  else if f.hasInfinity && x.magnitude == f.topExponent then some (.infinity x.negative)
  else if x.magnitude > f.maxFinite then some .nan
  else none

/-- Decode every bit pattern, preserving the sign of a zero. -/
def ScalarFloat.value (x : ScalarFloat) : FloatNumber :=
  match x.special? with
  | some number => number
  | none =>
    let m : Int := x.significand
    let e := x.scale
    .finite (mkRat ((if x.negative then -m else m) * 2 ^ e.toNat) (2 ^ (-e).toNat))

end MojoGrimoire.Core
