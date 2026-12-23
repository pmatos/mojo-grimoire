import MojoGrimoire.Core.FloatRound
import MojoGrimoire.Core.TypeText

/-!
How the name of a struct says the values of its parameters (#1814), as in
`N[3 : SIMD[DType.int, 1]]`. A number says its type; a `Bool` does not.

A floating-point number has as many significant digits as tell apart any two
values of its type, not the fewest that give this one, as `print` writes. They
stand with a point as long as at most three zeros fill up the places, and
otherwise after the first digit with an exponent: `0.10000000000000001`,
`1.0E+5`.
-/

namespace MojoGrimoire.Core

/-- The significant digits with which a value of the format is written. -/
def FloatFormat.parameterDigits (f : FloatFormat) : Nat := 2 + (f.fractionBits + 1) * 59 / 196

/-- The positive number `q` rounded to `n` significant digits, without zeros at
their end, and the power of ten of the last one. -/
def significantDigits (q : Rat) (n : Nat) : Nat × Int :=
  let estimate : Int := (toString q.num.natAbs).length - (toString q.den).length
  let e := if (10 : Rat) ^ estimate ≤ q then estimate else estimate - 1
  let last := e - (n - 1)
  let d := (q / (10 : Rat) ^ last + 1 / 2).floor.toNat
  dropZeros n d last
where
  /-- Drops at most `k` zeros from the end of `d`. -/
  dropZeros : Nat → Nat → Int → Nat × Int
    | 0, d, e => (d, e)
    | k + 1, d, e => if d % 10 == 0 then dropZeros k (d / 10) (e + 1) else (d, e)

/-- The digits `d`, the last of which counts the power `e` of ten, as a
parameter writes them. -/
def paddedDecimal (d : Nat) (e : Int) : String :=
  let digits := toString d
  let first := e + digits.length - 1
  if e ≥ 0 && e ≤ 3 then digits ++ String.ofList (List.replicate e.toNat '0')
  else if e < 0 && first ≥ 0 then
    let whole := digits.toList.take (first.toNat + 1)
    String.ofList whole ++ "." ++ String.ofList (digits.toList.drop (first.toNat + 1))
  else if e < 0 && first ≥ -3 then "0." ++ String.ofList (List.replicate (-first - 1).toNat '0') ++ digits
  else
    let rest := digits.toList.drop 1
    s!"{String.ofList (digits.toList.take 1)}.{if rest.isEmpty then "0" else String.ofList rest}E" ++
      s!"{if first ≥ 0 then "+" else "-"}{first.natAbs}"

/-- A floating-point value as a parameter writes it, without its type; none for
one that is no number. -/
def ScalarFloat.parameterText (x : ScalarFloat) : Option String :=
  match x.value with
  | .finite q =>
    if q == 0 then some "0" else
    let (d, e) := significantDigits (if q < 0 then -q else q) x.format.parameterDigits
    some ((if q < 0 then "-" else "") ++ paddedDecimal d e)
  | .negativeZero => some "-0"
  | .infinity negative => some (if negative then "-Inf" else "+Inf")
  | .nan => none

/-- The number `x` of the type `t` as a parameter writes it. -/
def numberParameter (t : NumTy) (x : Number) : Option String := do
  let text ← match t, x with
    | _, .int n => some (toString n.toInt)
    | .float f, .literal v => (ScalarFloat.ofLiteral f v).parameterText
    | _, .float v => v.parameterText
    | _, _ => none
  pure s!"{text} : {t.simdName}"

end MojoGrimoire.Core
