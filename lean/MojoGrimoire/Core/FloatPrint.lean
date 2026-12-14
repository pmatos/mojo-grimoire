import MojoGrimoire.Core.FloatRound

/-!
The shortest decimal spelling of a floating-point scalar (#1028).
Work in the rounding interval between the midpoints to the neighbours
of the stored value. Scale all three points together by powers of ten,
so each choice of another digit uses exact integer arithmetic.
-/

namespace MojoGrimoire.Core

/-- A shortest spelling must round back in this format. -/
def FloatFormat.printFormat : FloatFormat → FloatFormat
  | .float16 | .bfloat16 | .float32 => .float32
  | .float64 | .e4m3fn | .e4m3fnuz | .e5m2 | .e5m2fnuz => .float64

/-- `n / d` is the magnitude in units of the last decimal place tried.
`low / d` and `high / d` are the distances to the two midpoints. The
endpoints are included only when the binary significand is even.
If neither adjacent integer belongs, try one more decimal place. -/
def shortestDigits (n d low high : Nat) (closed : Bool) : Nat → Nat
  | 0 => nearestEven (n / d) (n % d) d
  | remaining + 1 =>
    let r := n % d
    let down := r < low || (closed && r == low)
    let up := d - r < high || (closed && d - r == high)
    if down && up then nearestEven (n / d) r d
    else if down then n / d
    else if up then n / d + 1
    else shortestDigits (10 * n) d (10 * low) (10 * high) closed remaining

/-- Significant decimal digits of a nonzero finite magnitude and the
decimal exponent of the first digit. Four units per binary spacing make
both distances integral, even when the previous binade has half the
spacing. At most seventeen decimal digits suffice for a significand of
at most 53 bits. A first digit rounding up to ten carries into the exponent. -/
def ScalarFloat.shortest (x : ScalarFloat) : Nat × Int :=
  let m := x.significand
  let scale := x.scale - 2
  let unit := 2 ^ scale.toNat
  let d := 2 ^ (-scale).toNat
  -- 10^59 < 2^196 and 2^93 < 10^28 put log10(2) between 0.3010
  -- and 0.3011. For |b| ≤ 1074, using 0.301 b costs less than 0.108.
  -- Add 0.5 to cover this and the significand (less than 0.302 on
  -- this scale). The estimate is exact or one high.
  let b := (m.log2 : Int) + x.scale
  let e := (301 * b + 500) / 1000
  let unit := unit * 10 ^ (-e).toNat
  let d := d * 10 ^ e.toNat
  let below := 4 * m * unit < d
  let unit := if below then 10 * unit else unit
  let e := if below then e - 1 else e
  let low := if x.exponent > 1 && m == x.format.hiddenBit then unit else 2 * unit
  let digits := shortestDigits (4 * m * unit) d low (2 * unit) (m % 2 == 0) 16
  if digits == 10 then (1, e + 1) else (digits, e)

/-- Write significant digits with the point after the first digit,
followed by a signed exponent of at least two digits. -/
def scientificDecimal (digits : String) (e : Int) : String :=
  let mantissa := if digits.length == 1 then digits
    else (digits.take 1).toString ++ "." ++ (digits.drop 1).toString
  let sign := if e < 0 then "-" else "+"
  mantissa ++ "e" ++ sign ++ (if e.natAbs < 10 then "0" else "") ++ toString e.natAbs

/-- Place the decimal point and supply leading or trailing zeros. Even
an integer in plain notation has a digit after the point. -/
def plainDecimal (digits : String) (e : Int) : String :=
  let zeros := fun n => String.ofList (List.replicate n '0')
  let point := e.toNat + 1
  if e < 0 then "0." ++ zeros (e.natAbs - 1) ++ digits
  else if point >= digits.length then digits ++ zeros (point - digits.length) ++ ".0"
  else (digits.take point).toString ++ "." ++ (digits.drop point).toString

/-- Printed text of a scalar, with scientific notation chosen *after*
rounding to the shortest decimal. -/
def ScalarFloat.render (x : ScalarFloat) : String :=
  let sign := if x.negative then "-" else ""
  match x.special? with
  | some .nan => "nan"
  | some (.infinity _) => sign ++ "inf"
  | some _ => sign ++ "0.0"
  | none =>
    let (digits, e) := (x.cast x.format.printFormat).shortest
    let text := if e < -4 || e >= 16 then scientificDecimal else plainDecimal
    sign ++ text (toString digits) e

end MojoGrimoire.Core
