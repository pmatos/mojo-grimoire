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

/-- `x` to the power of `y` as C's `pow` gives it, where the exact result tells:
`y` is a whole number or half of an odd one. The function is off by less than
0.53 of the distance between two numbers of the format, so its result is the
nearest one unless the exact result is close to the middle of two. -/
def ScalarFloat.foreignPower? (x y : ScalarFloat) : Option ScalarFloat := do
  let f := x.format
  let b ← x.value.rational?
  let e ← y.value.rational?
  guard (e.den ≤ 2 && e.num.natAbs ≤ 4096 && !(b == 0 && (e < 0 || x.negative)) && !(e.den == 2 && b < 0))
  let root ← if e.den == 1 then some b else (FloatNumber.finite b).sqrt.rational?
  let q := root ^ e.num
  -- What is a thirtieth of the last place lower or higher gives the same number.
  let margin : Rat := (2 : Rat) ^ (-(f.fractionBits + 5 : Int))
  let near (r : Rat) := ScalarFloat.round f (.finite r)
  let z := near q
  guard (near (q * (1 - margin)) == near (q * (1 + margin)) || z.value == .finite q)
  guard (!z.value.isInfinite && (q == 0 || z.magnitude ≥ f.hiddenBit))
  return z

end MojoGrimoire.Core
