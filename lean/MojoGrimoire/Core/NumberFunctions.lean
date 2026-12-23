import MojoGrimoire.Core.FloatOps
import MojoGrimoire.Core.IntegerOps
import MojoGrimoire.Core.Number
import MojoGrimoire.Core.Types

/-!
The functions of numbers that no operator gives (#1824).

Each has one exact result, which is then rounded once to the type of its
arguments: the whole number nearest to a value or between it and zero, and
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

/-- The functions that give a whole number near a value, by name. -/
def wholeFunctions : List (Name × (FloatNumber → FloatNumber)) :=
  [("trunc", .trunc), ("nearest", .nearest)]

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
