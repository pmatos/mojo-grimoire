import MojoGrimoire.Core.FloatPowerLog

/-!
The exponential calculation for floating powers (#1028). The argument
is bounded before range reduction. This keeps the integer used to form
a power of two small even when the argument is infinite.
-/

namespace MojoGrimoire.Core.FloatPower

/-- Limit the exponential argument to the working interval. The upper
bound is selected for NaN, for which both comparisons are false. -/
def clampExp (f : FloatFormat) (x : FloatNumber) : FloatNumber :=
  let (minArg, maxArg) : Rat × Rat := if f == .float64 then
    (-709.436139303, 709.437) else (-88.3762626647949, 88.3762626647950)
  let lo := rounded f (.finite minArg)
  let hi := rounded f (.finite maxArg)
  if FloatCmp.lt.eval x lo then lo
  else if FloatCmp.lt.eval x hi then x
  else hi

/-- Reciprocals of the factorials up to degree thirteen or seven. Form
each denominator from its predecessor, then round the coefficients. -/
def expCoefficients (f : FloatFormat) : List FloatNumber := Id.run do
  let degree := if f == .float64 then 13 else 7
  let mut denominator := 1
  let mut terms : List Rat := [1]
  for i in [1:degree + 1] do
    denominator := denominator * i
    terms := mkRat 1 denominator :: terms
  return coefficients f terms

/-- The eight rounded coefficients for single precision. -/
def expSingleTerms : List FloatNumber := expCoefficients .float32

/-- The fourteen rounded coefficients for double precision. -/
def expDoubleTerms : List FloatNumber := expCoefficients .float64

/-- Evaluate from the term of highest degree. Each working precision
uses its fixed list of already rounded coefficients. -/
def expTaylor (f : FloatFormat) (z : FloatNumber) : FloatNumber :=
  let terms := match f with
    | .float64 => expDoubleTerms
    | .float32 => expSingleTerms
    | _ => expCoefficients f
  polynomial f z terms

/-- A scale with zero fraction and biased exponent k plus the bias.
This gives zero or infinity when the exponent field is all zeros or
all ones, respectively. -/
def expScale (f : FloatFormat) (k : Int) : FloatNumber :=
  (ScalarFloat.ofBits f ((k + f.bias).toNat * f.hiddenBit)).value

/-- Exponential in the working precision. Split the argument into k
times log(2) and a small remainder. Subtract the two parts of log(2)
separately at double precision, using fused operations. -/
def expWide (x : ScalarFloat) : ScalarFloat :=
  let f := working x.format
  let a := clampExp f x.value
  let logTwoE := rounded f (.finite 1.442695040888963407359924681001892137426646)
  let k := (fused f a logTwoE (.finite (1/2))).floor
  let reduced := fused f k (logTwoHigh f).neg a
  let z := if f == .float64 then fused f k logTwoLow.neg reduced else reduced
  let scale := match k.truncate? with
    | some n => expScale f n
    | none => k
  let result := rounded f ((expTaylor f z).mul scale)
  ScalarFloat.round f (if FloatCmp.lt.eval result a then a else result)

end MojoGrimoire.Core.FloatPower
