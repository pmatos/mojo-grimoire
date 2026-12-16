import MojoGrimoire.Core.FloatOps

/-!
The four-bit and exponent-only scalar formats (#1028). Neither is an
ordinary arithmetic format. Keep the two encodings distinct while
sharing the exact values, comparisons and products of ordinary scalars.
The numerical operations are independent of source-level availability.
-/

namespace MojoGrimoire.Core

/-- Two scalar formats with their own rules for converting literals. -/
inductive SpecialFloatFormat where
  | e2m1fn
  | e8m0fnu
  deriving DecidableEq, Repr

def SpecialFloatFormat.width : SpecialFloatFormat → Nat
  | .e2m1fn => 4
  | .e8m0fnu => 8

/-- The short scalar spelling. -/
def SpecialFloatFormat.name : SpecialFloatFormat → String
  | .e2m1fn => "Float4_e2m1fn"
  | .e8m0fnu => "Float8_e8m0fnu"

/-- Formats with a special conversion and printing rule. -/
def SpecialFloatFormat.all : List SpecialFloatFormat := [.e2m1fn, .e8m0fnu]

/-- Recognize a short scalar name, including its case. -/
def SpecialFloatFormat.ofName? (name : String) : Option SpecialFloatFormat :=
  all.find? (·.name == name)

/-- Recognize a scalar or one-lane SIMD element type. -/
def SpecialFloatFormat.ofDType? (field : String) (lanes : Nat := 1) : Option SpecialFloatFormat :=
  let fields := all.map fun f => (f.name.toLower, f)
  if lanes == 1 then fields.lookup field else none

/-- A lane, including the two four-bit zeros and the exponent-only NaN. -/
structure SpecialFloat where
  format : SpecialFloatFormat
  bits : BitVec format.width
  deriving DecidableEq, Repr

/-- Keep the low bits of an encoding. The default encoding is all zeros. -/
def SpecialFloat.ofBits (f : SpecialFloatFormat) (bits : Nat := 0) : SpecialFloat :=
  ⟨f, BitVec.ofNat f.width bits⟩

/-- Decode without changing the sign of a four-bit zero. The exponent-only
encoding zero is the nonzero number 2^-127. -/
def SpecialFloat.value (x : SpecialFloat) : FloatNumber :=
  let b := x.bits.toNat
  match x.format with
  | .e2m1fn =>
    let magnitudes : Array Rat := #[0, 1/2, 1, 3/2, 2, 3, 4, 6]
    let q := magnitudes[b % 8]'(Nat.mod_lt _ (by decide))
    if b < 8 then .finite q else (FloatNumber.finite q).neg
  | .e8m0fnu =>
    if b == 255 then .nan
    else .finite (mkRat (2 ^ (b - 127)) (2 ^ (127 - b)))

/-- Widen exactly to Float32 before any further conversion. -/
def SpecialFloat.cast (x : SpecialFloat) (f : FloatFormat) : ScalarFloat :=
  (ScalarFloat.round .float32 x.value).cast f

/-- Round a magnitude to a half, unit or double-unit grid. Each doubling
of the spacing advances the encoding by two. At magnitude seven the
rounded encoding no longer fits. A decimal literal then keeps the
largest exponent with the fraction cleared. Stored values saturate. -/
def SpecialFloat.roundFour (negative : Bool) (q : Rat) (literal : Bool := false) : SpecialFloat :=
  let magnitude :=
    if q.num.natAbs >= 7 * q.den then
      if literal then 6 else 7
    else
      let e := (binaryExponent q).toNat
      let n := 2 * q.num.natAbs
      let d := q.den <<< e
      2 * e + nearestEven (n / d) (n % d) d
  ofBits .e2m1fn ((if negative then 8 else 0) + magnitude)

/-- A four-bit conversion retains the sign even when a non-finite value
becomes zero. An exponent-only conversion takes the magnitude in Float32
and rounds up. In the subnormal interval the first breakpoint is half the
smallest normal. The largest finite exponent clamps any further carry. -/
def SpecialFloat.ofFloat (f : SpecialFloatFormat) (x : ScalarFloat) : SpecialFloat :=
  match f with
  | .e2m1fn =>
    match x.value with
    | .finite q => roundFour x.negative q
    | _ => roundFour x.negative 0
  | .e8m0fnu =>
    let y := x.cast .float32
    let e := y.exponent
    let bit := y.format.hiddenBit
    let threshold := if e == 0 then bit / 2 else bit
    let rounded := if y.significand > threshold then e + 1 else e
    ofBits f (if e == 255 then 255 else min 254 rounded)

/-- The four-bit format rounds the exact decimal. With a nonzero
coefficient and a positive exponent, the lower bound ten already gives
the overflow result. For negative exponents, the coefficient's binary
length bounds the power of ten needed to distinguish a value from zero.
The exponent-only format uses the Float32 conversion (D-0029). -/
def SpecialFloat.ofDecimal (f : SpecialFloatFormat) (negative : Bool)
    (coefficient : Nat) (exponent : Int) : SpecialFloat :=
  match f with
  | .e2m1fn =>
    let q : Rat :=
      if coefficient == 0 || exponent < -(coefficient.log2 : Int) - 1 then 0
      else if exponent > 0 then 10
      else mkRat coefficient (10 ^ (-exponent).toNat)
    roundFour negative q (literal := true)
  | .e8m0fnu =>
    ofFloat f (ScalarFloat.ofDecimal .float32 negative coefficient exponent)

/-- An integer literal rounds to the nearest representable magnitude.
The midpoint between successive powers of two selects the higher one.
An exponent of 128 or more selects the NaN encoding. -/
def SpecialFloat.ofIntLiteral (f : SpecialFloatFormat) (n : Int) : SpecialFloat :=
  match f with
  | .e2m1fn => roundFour (n < 0) n
  | .e8m0fnu =>
    let m := n.natAbs
    let e := m.log2
    if m == 0 then ofBits f
    else if e > 127 then ofBits f 255
    else ofBits f (127 + e + (if 2 * m >= 3 * 2^e then 1 else 0))

/-- Read a stored integer with its own width and signedness. Conversion
through Float32 can round an exponent-only result up even when an
integer literal of the same magnitude rounds down. -/
def SpecialFloat.ofInt (f : SpecialFloatFormat) (x : ScalarInt) : SpecialFloat :=
  ofFloat f (ScalarFloat.ofRuntimeInt .float32 x)

/-- Clear the four-bit sign. The exponent-only format has no sign bit. -/
def SpecialFloat.abs (x : SpecialFloat) : SpecialFloat :=
  match x.format with
  | .e2m1fn => ofBits x.format (x.bits.toNat % 8)
  | .e8m0fnu => x

/-- All four-bit products fit exactly in Float32. Products of two
powers of two may overflow Float32 to infinity, giving the exponent-only
NaN on conversion back. Underflow rounds back to the least power. -/
def SpecialFloat.mul? (x y : SpecialFloat) : Option SpecialFloat := do
  guard (x.format == y.format)
  return ofFloat x.format (ScalarFloat.round .float32 (x.value.mul y.value))

/-- Compare the two exact values, including unordered NaN and equal zeros. -/
def FloatCmp.evalSpecial? (op : FloatCmp) (x y : SpecialFloat) : Option Bool :=
  if x.format == y.format then some (op.eval x.value y.value) else none

/-- Direct spelling is available only for the exponent-only format. -/
def SpecialFloat.render? (x : SpecialFloat) : Option String :=
  match x.format with
  | .e2m1fn => none
  | .e8m0fnu =>
    let b := x.bits.toNat
    some (if b == 255 then "nan" else "2**" ++ toString ((b : Int) - 127))

end MojoGrimoire.Core
