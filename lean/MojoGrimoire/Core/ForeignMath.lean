import MojoGrimoire.Core.ForeignNumbers
import MojoGrimoire.Core.NumberFunctions

/-!
The functions of C's `math.h` that have one exact result, which is rounded once
(#2086). The others, such as `sin` and `exp`, are close to theirs, and the last
digit is the library's own.
-/

namespace MojoGrimoire.Core

/-- The whole number nearest to `x`, and the one further from 0 from the
middle, as C's `round` gives it. -/
def FloatNumber.nearestAway : FloatNumber → FloatNumber
  | .finite q =>
    let m := ((if q < 0 then -q else q) + mkRat 1 2).floor
    if m == 0 then .zero (q < 0) else .finite (if q < 0 then -(m : Rat) else m)
  | x => x

/-- The magnitude of `x`. -/
def FloatNumber.magnitude (x : FloatNumber) : FloatNumber := if x.negative then x.neg else x

/-- What is left of `x` after the whole multiple of `y` that is nearest to it on
the side of 0. It has the sign of `x`. -/
def FloatNumber.truncatedRemainder (x y : FloatNumber) : FloatNumber :=
  match x, y with
  | .nan, _ | _, .nan | .infinity _, _ => .nan
  | _, .infinity _ => x
  | _, _ =>
    if !y.toBool then .nan else
    let r := x.add ((x.div y).trunc.mul y).neg
    if r.toBool then r else .zero x.negative

/-- The larger of two numbers, of which one that is no number does not count,
and 0 is above -0. -/
def FloatNumber.larger (x y : FloatNumber) : FloatNumber :=
  match x.order? y with
  | some .lt => y
  | some .gt => x
  | some .eq => if x.negative then y else x
  | none => if x.isNaN then y else x

/-- How far `x` is above `y`, and 0 when it is not. -/
def FloatNumber.excess (x y : FloatNumber) : FloatNumber :=
  match x.order? y with
  | some .gt => x.add y.neg
  | some _ => .finite 0
  | none => .nan

/-- The functions of C from one number to one. -/
def foreignFloatFunctions : List (Name × (FloatNumber → FloatNumber)) :=
  [("sqrt", .sqrt), ("fabs", .magnitude), ("floor", .floor), ("ceil", .ceil), ("trunc", .trunc),
   ("round", .nearestAway), ("rint", .nearest), ("nearbyint", .nearest)]

/-- The functions of C from two numbers to one. -/
def foreignFloatPairs : List (Name × (FloatNumber → FloatNumber → FloatNumber)) :=
  [("fmod", .truncatedRemainder), ("remainder", .nearestRemainder), ("copysign", .copySign), ("fmax", .larger),
   ("fmin", fun x y => (x.neg.larger y.neg).neg), ("fdim", .excess)]

/-- `x * 2 ^ e`, rounded once. -/
def ScalarFloat.timesPower (x : ScalarFloat) (e : Int) : ScalarFloat :=
  match x.value with
  | .finite q =>
    -- Beyond these the result is an infinity or 0, whatever `x` is.
    let e := max (-3000) (min 3000 e)
    let q := q * (2 : Rat) ^ e
    let y := ScalarFloat.round x.format (.finite q)
    if y.magnitude == 0 then .round x.format (.zero x.negative) else y
  | _ => x

/-- The exact number that `x` is, if it is finite. -/
def FloatNumber.rational? : FloatNumber → Option Rat
  | .finite q => some q
  | .negativeZero => some 0
  | _ => none

/-- The number of the format `f` that is nearest to `q`, for a function of C that is off by less
than 0.53 of the distance between two numbers. There is none when `q` is so close to the
middle of two that the function may give either, or below the smallest number with all its digits. -/
def nearestSurely (f : FloatFormat) (q : Rat) : Option ScalarFloat := do
  -- What is a thirtieth of the last place lower or higher gives the same number.
  let margin : Rat := (2 : Rat) ^ (-(f.fractionBits + 5 : Int))
  let near (r : Rat) := ScalarFloat.round f (.finite r)
  let z := near q
  if z.value != .finite q then
    guard (near (q * (1 - margin)) == near (q * (1 + margin)) && z.magnitude ≥ f.hiddenBit)
  return z

/-- The number of the error of a function that has no result for its argument. -/
def domainError : Int := 33

/-- `pow(x, y)` where one of the two is no number or an infinity, or where `x` is 0 or 1 or `y`
is 0, with the number of the error that it notes. -/
def FloatNumber.specialPower? (x y : FloatNumber) : Option (FloatNumber × Option Int) :=
  let odd := match y with
    | .finite e => e.den == 1 && e.num % 2 != 0
    | _ => false
  let signed (r : FloatNumber) := if x.negative && odd then r.neg else r
  if !y.isNaN && !y.toBool || x == .finite 1 then some (.finite 1, none)
  else if x.isNaN || y.isNaN then some (.nan, none)
  else if y.isInfinite then
    match x.magnitude.order? (.finite 1) with
    | some .eq => some (.finite 1, none)
    | o => some (if (o == some .gt) == y.negative then .zero false else .infinity false, none)
  else if !x.toBool then
    if y.negative then some (signed (.infinity false), some rangeError) else some (signed (.zero false), none)
  else if x.isInfinite then some (signed (if y.negative then .zero false else .infinity false), none)
  else none

/-- `x` to the power of `y` as C's `pow` gives it, with the number of the error that it notes. A
result that is not `nearestSurely` the exact one has a last digit that the library chooses, and
so has one with a `y` that is neither a whole number nor half of an odd one, and there is none here. -/
def ScalarFloat.foreignPower? (x y : ScalarFloat) : Option (ScalarFloat × Option Int) := do
  let f := x.format
  if let some (r, e) := x.value.specialPower? y.value then return (.round f r, e)
  let b ← x.value.rational?
  let e ← y.value.rational?
  if e.den != 1 && b < 0 then return (.round f .nan, some domainError)
  guard (e.den ≤ 2 && e.num.natAbs ≤ 4096)
  let root ← if e.den == 1 then some b else (FloatNumber.finite b).sqrt.rational?
  let q := root ^ e.num
  let z := ScalarFloat.round f (.finite q)
  -- Far too large or too small, however it is rounded.
  if z.value.isInfinite then return (z, some rangeError)
  if z.magnitude == 0 then return (.round f (.zero (q < 0)), some rangeError)
  return (← nearestSurely f q, none)

/-- `hypot(x, y)`, the root of `x * x + y * y`, with the number of the error that it notes. An
infinity counts more than what is no number. -/
def ScalarFloat.foreignHypotenuse? (x y : ScalarFloat) : Option (ScalarFloat × Option Int) := do
  let f := x.format
  if x.value.isInfinite || y.value.isInfinite then return (.round f (.infinity false), none)
  if x.value.isNaN || y.value.isNaN then return (.round f .nan, none)
  let a ← x.value.rational?
  let b ← y.value.rational?
  let q ← (FloatNumber.finite (a * a + b * b)).sqrt.rational?
  let z := ScalarFloat.round f (.finite q)
  if z.value.isInfinite then return (z, some rangeError)
  return (← nearestSurely f q, none)

end MojoGrimoire.Core
