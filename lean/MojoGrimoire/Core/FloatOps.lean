import MojoGrimoire.Core.FloatNumeric

/-!
Scalar floating-point arithmetic (#1028). The exact operations keep a
rational result until the particular arithmetic rule calls for rounding.
A remainder from stored values can round a product separately or fuse it
with the subtraction. Byte and BFloat16 operations can use a wider
intermediate followed by a conversion back. The numerical paths
are separate from the choice of path at a source expression.
-/

namespace MojoGrimoire.Core

/-- Either sign of zero. -/
def FloatNumber.zero (negative : Bool) : FloatNumber :=
  if negative then .negativeZero else .finite 0

/-- Both infinities, excluding NaNs. -/
def FloatNumber.isInfinite : FloatNumber → Bool
  | .infinity _ => true
  | _ => false

/-- Exact sum with the zero sign of ordinary stored addition.
An exact cancellation gives positive zero except for two negative zeros. -/
def FloatNumber.add (x y : FloatNumber) : FloatNumber :=
  match x, y with
  | .nan, _ | _, .nan => .nan
  | .infinity a, .infinity b => if a == b then x else .nan
  | .infinity _, _ => x
  | _, .infinity _ => y
  | .negativeZero, _ => y
  | _, .negativeZero => x
  | .finite a, .finite b => .finite (a + b)

/-- Exact product. A zero times an infinity has no numeric value. -/
def FloatNumber.mul (x y : FloatNumber) : FloatNumber :=
  let negative := x.negative != y.negative
  match x, y with
  | .nan, _ | _, .nan => .nan
  | .infinity _, _ | _, .infinity _ =>
    if x.toBool && y.toBool then .infinity negative else .nan
  | .finite a, .finite b =>
    if a == 0 || b == 0 then zero negative else .finite (a * b)
  | _, _ => zero negative

/-- Exact quotient with the exceptional results of stored division.
The sign also applies when the result is zero or infinite. -/
def FloatNumber.div (x y : FloatNumber) : FloatNumber :=
  let negative := x.negative != y.negative
  if x.isNaN || y.isNaN || (x.isInfinite && y.isInfinite) then .nan
  else if !y.toBool then if x.toBool then .infinity negative else .nan
  else if !x.toBool || y.isInfinite then zero negative
  else
    match x, y with
    | .finite a, .finite b => .finite (a / b)
    | _, _ => .infinity negative

/-- Greatest integral value no larger than the input. Preserve the sign
of zero, infinities and NaN. -/
def FloatNumber.floor : FloatNumber → FloatNumber
  | .finite q => .finite q.floor
  | x => x

/-- Truncation toward zero for the intermediate quotient of a remainder. -/
def FloatNumber.trunc (x : FloatNumber) : FloatNumber :=
  match x.truncate? with
  | some n => if n == 0 then zero x.negative else .finite n
  | none => x

/-- Binary floating-point operations on two operands of the same type. -/
inductive FloatOp where
  | add | sub | mul | div | floorDiv | mod
  deriving DecidableEq, Repr

/-- Two literals retain exact rational arithmetic. A literal sum of two
negative zeros gives positive zero. All three divisions by zero give NaN. -/
def FloatOp.evalLiteral (op : FloatOp) (x y : FloatNumber) : FloatNumber :=
  match op with
  | .add => if x.isNegativeZero && y.isNegativeZero then .finite 0 else x.add y
  | .sub => x.add y.neg
  | .mul => x.mul y
  | .div => quotient
  | .floorDiv => quotient.floor
  | .mod => x.add (quotient.floor.mul y).neg
where
  /-- All three literal division operations share this quotient. -/
  quotient : FloatNumber := if y.toBool then x.div y else .nan

/-- The quotient first rounds to the stored precision and then truncates
toward zero. A fused subtraction keeps the exact product until after
subtraction. The sign adjustment tests the original operands. Adding
positive zero when no adjustment is needed also clears a negative zero. -/
def FloatNumber.remainder (x y : FloatNumber) (round : FloatNumber → ScalarFloat)
    (fused : Bool) : ScalarFloat :=
  let q := (round (x.div y)).value.trunc
  let product := q.mul y
  let subtrahend := if fused then product else (round product).value
  let r := (round (x.add subtrahend.neg)).value
  let opposite := FloatCmp.lt.eval x (.finite 0) != FloatCmp.lt.eval y (.finite 0)
  round (r.add (if opposite && r.toBool then y else .finite 0))

/-- Arithmetic with a given rounding rule. Floor division rounds the
quotient before taking its floor. -/
def FloatOp.evalRounded (op : FloatOp) (x y : FloatNumber) (round : FloatNumber → ScalarFloat)
    (fuseRemainder : Bool) : ScalarFloat :=
  match op with
  | .add => round (x.add y)
  | .sub => round (x.add y.neg)
  | .mul => round (x.mul y)
  | .div => round (x.div y)
  | .floorDiv => round (round (x.div y)).value.floor
  | .mod => x.remainder y round fuseRemainder

/-- The direct path on two stored scalars. Each step rounds separately. -/
def FloatOp.evalStored? (op : FloatOp) (x y : ScalarFloat) : Option ScalarFloat := do
  guard (x.format == y.format)
  return op.evalRounded x.value y.value (ScalarFloat.round x.format ·) false

/-- The contrasting result when the product and subtraction contract, as
the default build may do (D-0031). `FloatOp.mod.evalStored?` is the remainder. -/
def ScalarFloat.fusedMod? (x y : ScalarFloat) : Option ScalarFloat := do
  guard (x.format == y.format && (x.format == .float32 || x.format == .float64))
  return x.value.remainder y.value (round x.format ·) true

/-- A run-time BFloat16 result rounds via Float32 before the conversion
that flushes subnormals. In a remainder the product stays exact until
the subtraction, even though the quotient rounds before truncation. -/
def FloatOp.evalRuntimeBFloat16? (op : FloatOp) (x y : ScalarFloat) : Option ScalarFloat := do
  guard (x.format == .bfloat16 && y.format == .bfloat16)
  let narrow := fun q => (ScalarFloat.round .float32 q).runtimeBFloat16
  return op.evalRounded x.value y.value narrow true

/-- A run-time byte negation widens the operand, reverses its sign and
converts back with saturation. Numeric widening is exact, so only
the conversion back needs rounding. Unary plus keeps every bit. -/
def ScalarFloat.runtimeByteUnary? (x : ScalarFloat) (minus : Bool) : Option ScalarFloat := do
  guard (x.format.width == 8)
  return if minus then round x.format x.value.neg (saturate := true) else x

/-- Byte arithmetic through Float32, with a saturating conversion back
to the original type. Finite nonzero byte values have at most four
significant bits and magnitudes from 2^-17 to 57344. They are exact
in Float32, so the first rounding is on the result. -/
def FloatOp.evalRuntimeByte? (op : FloatOp) (x y : ScalarFloat) : Option ScalarFloat := do
  guard (x.format == y.format && x.format.width == 8)
  match op with
  | .add | .sub | .mul | .div =>
    let result := op.evalRounded x.value y.value (ScalarFloat.round .float32 ·) false
    return result.cast x.format
  | .floorDiv | .mod => none

end MojoGrimoire.Core
