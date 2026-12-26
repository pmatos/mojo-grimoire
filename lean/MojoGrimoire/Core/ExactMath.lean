import MojoGrimoire.Core.MathNames
import MojoGrimoire.Core.Sine

/-!
The results of the functions of `std.math` that are known although the last
digits of others are not (#1824).

The library of the machine computes a tangent, a hyperbolic function, a root or
a logarithm to the base 2 or 10 with an error below the last place or about it.
So a result is known where the true value is a number of the type, and where it
is the angle of an axis or halfway between two.
-/

namespace MojoGrimoire.Core

namespace ExactMath

/-- `k` eighths of a turn: `k` times a quarter of pi. -/
def eighths (k : Int) : FloatNumber := .finite (k * mkRat (Sine.quarterTurn 200) (2 ^ 201))

/-- The whole number whose power to `k` is `n`, below 2 to the power of 18. -/
def wholeRoot? (k n : Nat) : Option Nat :=
  let r := (List.range 18).foldr (fun i r => if (r + 2 ^ i) ^ k ≤ n then r + 2 ^ i else r) 0
  if r ^ k == n then some r else none

/-- The number, not less than zero, whose power to `k` is `q`. -/
def root? (k : Nat) (q : Rat) : Option Rat := do
  some (mkRat (← wholeRoot? k q.num.natAbs) (← wholeRoot? k q.den))

/-- The whole number `e` for which `q` is 2 to the power of `e`. -/
def twoLog? (q : Rat) : Option Int :=
  let one (n : Nat) : Option Int := if n == 2 ^ n.log2 then some n.log2 else none
  if q ≤ 0 then none else if q.den == 1 then one q.num.natAbs
  else if q.num == 1 then (one q.den).map (-·) else none

/-- The whole number `e`, not less than zero, for which `q` is 10 to the power of `e`. -/
def tenLog? (q : Rat) : Option Int :=
  if q.den != 1 || q ≤ 0 then none else
  ((List.range 40).find? fun e => q.num.natAbs == 10 ^ e).map Int.ofNat

/-- The result of the function `g` for zero, with the sign that `x` has. -/
def ofZero? (g : Name) (x : FloatNumber) : Option FloatNumber :=
  match g with
  | "exp2" | "cosh" => some (.finite 1)
  | "log2" | "log10" => some (.infinity true)
  | "acos" => some (eighths 2)
  | "acosh" => some .nan
  | _ => some x

/-- The result of the function `g` for an infinity. In single precision the library
gives a number for some that have no result. -/
def ofInfinity? (f : FloatFormat) (g : Name) (negative : Bool) : Option FloatNumber :=
  match g with
  | "sinh" | "asinh" | "cbrt" => some (.infinity negative)
  | "cosh" => some (.infinity false)
  | "tanh" => some (.finite (if negative then -1 else 1))
  | "atan" => some (eighths (if negative then -2 else 2))
  | "expm1" => some (if negative then .finite (-1) else .infinity false)
  | "log1p" | "log2" | "log10" | "acosh" => some (if negative then .nan else .infinity false)
  | "tan" | "atanh" => some .nan
  | "asin" => some .nan
  | "acos" => if f == .float64 then some .nan else none
  | "exp2" => if f == .float64 then some (if negative then .finite 0 else .infinity false) else none
  | _ => none

/-- The result of the function `g` for the number `q`, which is not zero. -/
def ofFinite? (f : FloatFormat) (g : Name) (q : Rat) : Option FloatNumber :=
  let unit := q == 1 || q == -1
  match g with
  | "exp2" =>
    if q.den == 1 && q.num.natAbs ≤ (if f == .float64 then 1022 else 126) then some (.finite ((2 : Rat) ^ q.num)) else none
  | "log2" => if q < 0 then some .nan else (twoLog? q).map (.finite ·)
  | "log10" => if q < 0 then some .nan else (tenLog? q).map (.finite ·)
  | "log1p" => if q == -1 then some (.infinity true) else if q < -1 then some .nan else none
  | "cbrt" => (root? 3 (if q < 0 then -q else q)).map fun r => .finite (if q < 0 then -r else r)
  | "atan" => if unit then some (eighths q.num) else none
  | "asin" => if unit then some (eighths (2 * q.num)) else if q < -1 || q > 1 then some .nan else none
  | "acos" => if unit then some (if q == 1 then .finite 0 else eighths 4)
    else if f == .float64 && (q < -1 || q > 1) then some .nan else none
  | "acosh" => if q == 1 then some (.finite 0) else if q < 1 then some .nan else none
  | "atanh" => if unit then some (.infinity (q < 0)) else if q < -1 || q > 1 then some .nan else none
  | _ => none

/-- The result of the function `g`, one of `knownFunctions`, for the number `x` of the format
`f`, if it is known. -/
def one? (f : FloatFormat) (g : Name) : FloatNumber → Option FloatNumber
  | .finite q => if q == 0 then ofZero? g (.finite 0) else ofFinite? f g q
  | .negativeZero => ofZero? g .negativeZero
  | .infinity negative => ofInfinity? f g negative
  | .nan => if g == "tanh" || g == "exp2" || (g == "acos" && f != .float64) then none else some .nan

/-- The length of the longest side of a triangle with a right angle whose other two
are `x` and `y`, if it is known. An infinite side makes it infinite. -/
def hypot? (x y : FloatNumber) : Option FloatNumber :=
  match x, y with
  | .infinity _, _ | _, .infinity _ => some (.infinity false)
  | .nan, _ | _, .nan => some .nan
  | x, y =>
    let side : FloatNumber → Rat
      | .finite q => q
      | _ => 0
    let a := side x
    let b := side y
    if a == 0 || b == 0 then some (.finite (if a + b < 0 then -(a + b) else a + b))
    else (root? 2 (a * a + b * b)).map .finite

/-- The angle of the point at `x` to the right and `y` up, if it is known: on an axis
or halfway between two. The sign of a zero says on which side of the axis it is. -/
def atan2? (y x : FloatNumber) : Option FloatNumber :=
  if y matches .nan || x matches .nan then some .nan else
  let up (k : Int) : FloatNumber := eighths (if y.negative then -k else k)
  let halfway := if x.negative then 3 else 1
  match y, x with
  | .infinity _, .infinity _ => some (up halfway)
  | .infinity _, _ => some (up 2)
  | _, .infinity _ => some (if x.negative then up 4 else if y.negative then .negativeZero else .finite 0)
  | _, _ =>
    if !y.toBool then some (if x.negative then up 4 else y) else
    if !x.toBool then some (up 2) else
    if y == x || y == x.neg then some (up halfway) else none

/-- The result of the function `g`, one of `knownPairFunctions`, if it is known. -/
def two? (g : Name) (x y : FloatNumber) : Option FloatNumber :=
  if g == "hypot" then hypot? x y else atan2? x y

end ExactMath

/-- The result of the function `g` of `knownFunctions` for `x`, if it is known: in half
precision it is computed in single precision. -/
def ScalarFloat.exact? (g : Name) (x : ScalarFloat) : Option ScalarFloat :=
  (ExactMath.one? (FloatPower.working x.format) g x.value).map (.round x.format ·)

/-- The result of the function `g` of `knownPairFunctions` for `x` and `y`, if it is
known. -/
def ScalarFloat.exactPair? (g : Name) (x y : ScalarFloat) : Option ScalarFloat :=
  (ExactMath.two? g x.value y.value).map (.round x.format ·)

end MojoGrimoire.Core
