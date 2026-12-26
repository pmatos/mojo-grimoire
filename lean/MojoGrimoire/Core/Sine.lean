import MojoGrimoire.Core.FloatPower
import MojoGrimoire.Core.SingleSine

/-!
The exponential, the logarithm, the sine and the cosine of a floating-point
number (#1824).

The first two are the calculations that a power with a fractional exponent is
made of (`MojoGrimoire.Core.FloatPower`), step by step, so every digit is known.
The other two come from the C library of the machine. Its steps in single
precision are known (`MojoGrimoire.Core.SingleSine`). In double precision it gives
the number nearest to the true value, but for values close to the middle of two
numbers, where it can give the other one. So the true value is computed here,
to more than a hundred bits, and there is no result for such a value.
-/

namespace MojoGrimoire.Core

/-- `e` to the power of `x`. -/
def ScalarFloat.exp (x : ScalarFloat) : ScalarFloat := .round x.format (FloatPower.expWide x).value

/-- The natural logarithm of `x`. -/
def ScalarFloat.log (x : ScalarFloat) : ScalarFloat := .round x.format (FloatPower.logWide x true).value

namespace Sine

/-- The angle whose tangent is `1 / n`, in units of `2 ^ -p`, from its series. -/
def arctanInverse (p n : Nat) : Int :=
  let step (acc : Int × Int × Int) (i : Nat) : Int × Int × Int :=
    let (sum, term, sign) := acc
    (sum + sign * (term / (2 * i + 1)), term / (n * n), -sign)
  ((List.range (p / 4 + 2)).foldl step (0, 2 ^ p / n, 1)).1

/-- A quarter of a turn, half of pi, in units of `2 ^ -p`. -/
def quarterTurn (p : Nat) : Int := 8 * arctanInverse p 5 - 2 * arctanInverse p 239

/-- The sum of the series `1 - r² / (a (a + 1)) + …` in units of `2 ^ -p`, where
`square` is `r²` in the same units: the cosine of `r` for `a = 1`, and its sine
divided by `r` for `a = 2`. -/
def series (p : Nat) (square : Int) (a : Nat) : Int :=
  let step (acc : Int × Int) (i : Nat) : Int × Int :=
    let (sum, term) := acc
    (sum + term, -(term * square / 2 ^ p) / ((2 * i + a) * (2 * i + a + 1)))
  ((List.range (p / 4 + 2)).foldl step (0, 2 ^ p)).1

/-- The sine of `x` plus `turns` quarters of a turn, in units of `2 ^ -p`. The
whole quarters are taken off first, so that at most half of one is left. -/
def scaledSine (p : Nat) (x : Rat) (turns : Nat) : Int :=
  let x := (x * 2 ^ p).floor
  let quarter := quarterTurn p
  let k := (2 * x + quarter) / (2 * quarter)
  let r := x - k * quarter
  let square := r * r / 2 ^ p
  let k := (k + turns) % 4
  let v := if k % 2 == 0 then r * series p square 2 / 2 ^ p else series p square 1
  if k < 2 then v else -v

/-- Whether the number of the format `f` that is nearest to `v` is the one that
the library gives: unless `v` is close to the middle of two. How close is
measured: the largest error seen in 2,900,000 results in double precision was
0.516 units of the last place, and 0.56 in single precision. -/
def certain (f : FloatFormat) (v : Rat) : Bool :=
  let v := if v < 0 then -v else v
  let unit : Rat := 2 ^ (binaryExponent v - f.fractionBits)
  let places := v / unit
  let off := places - places.floor - 1 / 2
  let near : Rat := if f == .float64 then 3 / 100 else 7 / 100
  off < -near || off > near

/-- The sine of `x` plus `turns` quarters of a turn, 0 or 1: the true value, or one that
is as near to it as any number of the format `f`. Next to zero it is `x`, or 1. -/
def trueValue (turns : Nat) : FloatNumber → FloatNumber
  | .finite x =>
    let e := if x == 0 then 0 else binaryExponent (if x < 0 then -x else x)
    if x == 0 || e < -30 then (if turns == 0 then .finite x else .finite 1) else
    let p := 200 + e.toNat
    .finite (mkRat (scaledSine p x turns) (2 ^ p))
  | .negativeZero => if turns == 0 then .negativeZero else .finite 1
  | _ => .nan

/-- That sine, if the library's result is known. -/
def value? (f : FloatFormat) (turns : Nat) (x : FloatNumber) : Option FloatNumber := do
  if let (.float32, .finite q) := (f, x) then
    if -120 < q && q < 120 && q != 0 then return .finite (← SingleSine.value? q turns)
  let v := trueValue turns x
  if let .finite q := v then
    -- A result that is `x` or 1 is known.
    guard (v == x || q == 1 || certain f q)
  some v

end Sine

/-- The sine of `x` plus `turns` quarters of a turn, if it is known: one of half
precision is computed in single precision. -/
def ScalarFloat.sine? (turns : Nat) (x : ScalarFloat) : Option ScalarFloat := do
  let f := FloatPower.working x.format
  let v ← Sine.value? f turns x.value
  some (.round x.format (ScalarFloat.round f v).value)

/-- The number nearest to the sine of `x` plus `turns` quarters of a turn, which is at
most one step away from the library's result. -/
def ScalarFloat.nearSine (turns : Nat) (x : ScalarFloat) : ScalarFloat :=
  .round x.format (Sine.trueValue turns x.value)

/-- The functions of one floating-point number that depend on its type, by name. -/
def scalarFunctions : List (String × (ScalarFloat → Option ScalarFloat)) :=
  [("exp", fun x => some x.exp), ("log", fun x => some x.log),
   ("sin", ScalarFloat.sine? 0), ("cos", ScalarFloat.sine? 1),
   ("nearcos", fun x => some (x.nearSine 1))]

end MojoGrimoire.Core
