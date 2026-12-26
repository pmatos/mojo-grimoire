import MojoGrimoire.Core.FloatOps
import MojoGrimoire.Core.IntegerOps
import MojoGrimoire.Core.Number
import MojoGrimoire.Core.Quick.Names

/-!
The functions of numbers that no operator gives (#1824).

Each has one exact result, which is then rounded once to the type of its
arguments: the whole number nearest to a value or beside it, the square
root, the parts of a number, the product and sum of three, and
the remainder of a power. The digits of an integer are text.
-/

namespace MojoGrimoire.Core

/-- The whole number nearest to `x`, and the even one from the middle. A
result of zero keeps the sign of `x`. -/
def FloatNumber.nearest : FloatNumber → FloatNumber
  | .finite q =>
    let n := q.num.natAbs
    let m := nearestEven (n / q.den) (n % q.den) q.den
    if m == 0 then .zero (q < 0) else .finite (if q < 0 then -(m : Rat) else m)
  | x => x

/-- The least whole number that is not less than `x`. -/
def FloatNumber.ceil (x : FloatNumber) : FloatNumber := x.neg.floor.neg

/-- A number that rounds to any format as the square root of `x` does: the
root cut off after 64 bits or more, and one more bit when something was cut
off. -/
def FloatNumber.sqrt : FloatNumber → FloatNumber
  | .finite q =>
    if q < 0 then .nan else
    let n : Nat := q.num.natAbs * q.den * 4 ^ 64
    let r := n.sqrt
    .finite (mkRat (2 * r + (if r * r == n then 0 else 1) : Nat) (2 * q.den * 2 ^ 64))
  | .infinity true => .nan
  | x => x

/-- The parts of `x`: a fraction whose magnitude is a half or more and less
than 1, with the sign of `x`, and the exponent of the power of two that it
takes. Zero, an infinity and a NaN have the exponent 0. -/
def FloatNumber.parts : FloatNumber → FloatNumber × Int
  | .finite q =>
    if q == 0 then (.finite 0, 0) else
    let e := binaryExponent (if q < 0 then -q else q) + 1
    (.finite (q * (2 : Rat) ^ (-e)), e)
  | .negativeZero => (.finite 0, 0)
  | x => (x, 0)

/-- The functions of one floating-point number, by name. -/
def floatFunctions : List (Name × (FloatNumber → FloatNumber)) :=
  [("trunc", .trunc), ("nearest", .nearest), ("floor", .floor), ("ceil", .ceil), ("sqrt", .sqrt),
   ("fraction", (·.parts.1)), ("exponent", fun x => .finite x.parts.2)]

/-- `x` with the sign of `y`. -/
def FloatNumber.copySign (x y : FloatNumber) : FloatNumber :=
  if x.negative == y.negative then x else x.neg

/-- What is left of `x` after the whole multiple of `y` that is nearest to
it, the even one from the middle. A zero keeps the sign of `x`. -/
def FloatNumber.nearestRemainder (x y : FloatNumber) : FloatNumber :=
  match x, y with
  | .nan, _ | _, .nan | .infinity _, _ => .nan
  | _, .infinity _ => x
  | _, _ =>
    if !y.toBool then .nan else
    let r := x.add ((x.div y).nearest.mul y).neg
    if r.toBool then r else .zero x.negative

/-- The functions of two floating-point numbers, by name. -/
def floatPairFunctions : List (Name × (FloatNumber → FloatNumber → FloatNumber)) :=
  [("copysign", .copySign), ("remainder", .nearestRemainder)]

/-- The number of the type of `x` after `x` on the way to `y`: `y` itself where they
are equal, and the least number of its sign after zero. A NaN leads to a NaN. -/
def ScalarFloat.next (x y : ScalarFloat) : ScalarFloat :=
  match x.value.order? y.value with
  | none => .round x.format .nan
  | some .eq => y
  | some way =>
    if x.magnitude == 0 then x.format.pack (way == .gt) 1
    -- The bits of a number of greater magnitude are a greater number.
    else x.format.pack x.negative (if (way == .gt) == x.negative then x.magnitude + 1 else x.magnitude - 1)

/-- `x` times two to the power of `e`. The power is the number whose bits are
those of the exponent `e`, which wrap outside the exponents that `x`'s type
has. -/
def ScalarFloat.scaleBy (x : ScalarFloat) (e : Int) : ScalarFloat :=
  let f := x.format
  let bits := ((e + f.bias) * 2 ^ f.fractionBits) % (2 ^ f.width : Int)
  .round f (x.value.mul (ScalarFloat.ofBits f bits.toNat).value)

/-- The whole root of an integer, read as an `Int`: 0 for a negative one. -/
def ScalarInt.root (x : ScalarInt) : ScalarInt :=
  .ofInt x.kind (wrap x.toInt).toNat.sqrt

/-- The digits of the magnitude of the integer `x` in the base `b`, at most
16. -/
def magnitudeDigits (b : Nat) (x : ScalarInt) : String := String.ofList (Nat.toDigits b x.toInt.natAbs)

/-- `b ** e % m` in the integers, as a number of the kind of `b`. A negative
exponent stands for a power of the inverse of `b` modulo `m`. There is none
for the modulus 0, or for a base without that inverse. -/
def ScalarInt.powMod? (b e m : ScalarInt) : Option ScalarInt :=
  let n := m.toInt.natAbs
  let base := (b.toInt.emod n).toNat
  let exp := e.toInt.natAbs
  if n == 0 then none else do
    let base ← if e.toInt ≥ 0 then some base
      else if base.gcd n == 1 then some (inverse base n) else none
    let step (acc : Nat × Nat) (k : Nat) : Nat × Nat :=
      (if exp.testBit k then acc.1 * acc.2 % n else acc.1, acc.2 * acc.2 % n)
    let r := ((List.range (exp.log2 + 1)).foldl step (1 % n, base)).1
    some (.ofInt b.kind ((r : Int).fmod m.toInt))
where
  /-- The number that times `b` leaves 1 modulo `n`, for two numbers that
  share no divisor. -/
  inverse (b n : Nat) : Nat := (bezout (n.log2 * 2 + 4) b n 1 0 |>.emod n).toNat
  /-- The factor of the first of two numbers in their greatest common
  divisor, `x` and `y` being the factors of `a` and `b` so far. A step
  halves the numbers at least every second time. -/
  bezout : Nat → Nat → Nat → Int → Int → Int
    | 0, _, _, x, _ => x
    | fuel + 1, a, b, x, y => if b == 0 then x else bezout fuel b (a % b) y (x - (a / b : Nat) * y)

end MojoGrimoire.Core
