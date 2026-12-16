import MojoGrimoire.Core.FloatOps

/-!
The logarithm calculation for floating powers (#1028). The two working
precisions use different approximations near one. The order of rounding
matters both in forming the reduced argument and in combining the result
with the integral multiple of the logarithm of two.
-/

namespace MojoGrimoire.Core.FloatPower

/-- The two working precisions. A narrower operand fits Float32 exactly. -/
def working (f : FloatFormat) : FloatFormat :=
  if f == .float64 then .float64 else .float32

/-- The numerical value after one ordinary rounding. -/
def rounded (f : FloatFormat) (x : FloatNumber) : FloatNumber :=
  (ScalarFloat.round f x).value

/-- Multiply first, add to the exact product, then round the sum once. -/
def fused (f : FloatFormat) (a b c : FloatNumber) : FloatNumber :=
  rounded f ((a.mul b).add c)

/-- Coefficients in descending order of degree, rounded before use. -/
def coefficients (f : FloatFormat) (terms : List Rat) : List FloatNumber :=
  terms.map fun c => rounded f (.finite c)

/-- Horner evaluation with a single rounding per multiply-add. -/
def polynomial (f : FloatFormat) (x : FloatNumber) : List FloatNumber → FloatNumber
  | [] => .finite 0
  | a :: rest => rest.foldl (fun acc c => fused f acc x c) a

/-- The leading 32 significant bits of log(2), rounded to working precision. -/
def logTwoHigh (f : FloatFormat) : FloatNumber :=
  rounded f (.finite 0.693147180369123816490)

/-- The low term used with the leading bits at Float64 precision. -/
def logTwoLow : FloatNumber :=
  rounded .float64 (.finite 1.90821492927058770002e-10)

/-- Write a positive finite input as 2^k times (1+z). First normalize
the integer significand into `[1/2,1)`, even for a subnormal input. Double
that fraction and reduce k by one if it is below the rounded square
root of one half. Subtracting one is exact in either case. -/
def reduceLog (x : ScalarFloat) : Int × FloatNumber :=
  let m := x.significand
  let width := m.log2 + 1
  let fraction := mkRat m (2 ^ width)
  let exponent := x.scale + width
  let cutoff := rounded (working x.format) (.finite 0.70710678118654752440)
  if FloatCmp.lt.eval (.finite fraction) cutoff then
    (exponent - 1, .finite (2 * fraction - 1))
  else
    (exponent, .finite (fraction - 1))

/-- The single-precision approximation to log(1+z) uses z cubed
times a polynomial for the terms beyond the quadratic. -/
def logSingle (k : Int) (z : FloatNumber) : FloatNumber :=
  let terms := coefficients .float32
    [0.070376836292, -0.11514610310, 0.11676998740, -0.12420140846, 0.14249322787,
      -0.16668057665, 0.20000714765, -0.24999993993, 0.33333331174]
  let r := rounded .float32
  let z2 := r (z.mul z)
  let z3 := r (z2.mul z)
  let tail := r (z3.mul (polynomial .float32 z terms))
  let small := r (z.add (fused .float32 z2 (.finite (-1/2)) tail))
  fused .float32 (.finite k) (logTwoHigh .float32) small

/-- The double-precision correction after z - z^2/2 uses s = z/(2+z).
Evaluate two polynomials in the fourth power of s, alternating the
terms in s squared. The contracted calculation retains the exact
product in the even terms until adding the odd terms, and in the
correction until adding the low part of k times log(2). -/
def logDouble (k : Int) (z : FloatNumber) (fuseCorrection : Bool) : FloatNumber :=
  let odds := coefficients .float64
    [0.1479819860511658591, 0.1818357216161805012, 0.2857142874366239149, 0.6666666666666735130]
  let evens := coefficients .float64
    [0.1531383769920937332, 0.2222219843214978396, 0.3999999999940941908]
  let r := rounded .float64
  let addProduct (a product : FloatNumber) :=
    r (a.add (if fuseCorrection then product else r product))
  let s := r (z.div (r (z.add (.finite 2))))
  let s2 := r (s.mul s)
  let s4 := r (s2.mul s2)
  let odd := r (s2.mul (polynomial .float64 s4 odds))
  let even := s4.mul (polynomial .float64 s4 evens)
  let series := addProduct odd even
  let halfSquare := r ((z.mul (.finite (1/2))).mul z)
  let correction := s.mul (r (halfSquare.add series))
  let low := r (FloatNumber.mul (.finite k) logTwoLow)
  let tail := addProduct low correction
  let rest := r (halfSquare.add tail.neg)
  let small := r (z.add rest.neg)
  fused .float64 (.finite k) (logTwoHigh .float64) small

/-- Natural logarithm in the working precision, before any conversion
back to the type of the original base. The two zeros give negative
infinity and negative inputs give NaN. -/
def logWide (x : ScalarFloat) (fuseCorrection : Bool := false) : ScalarFloat :=
  let f := working x.format
  let y := match x.special? with
    | some (.infinity false) => FloatNumber.infinity false
    | some (.finite _) | some .negativeZero => .infinity true
    | some _ => .nan
    | none =>
      if x.negative then .nan
      else
        let (k, z) := reduceLog x
        if f == .float64 then logDouble k z fuseCorrection else logSingle k z
  ScalarFloat.round f y

end MojoGrimoire.Core.FloatPower
