import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Programs that use the floating-point types (#1028): the type a literal
takes, the operators that each format has, conversions and what `print`
writes, and the errors of mixing two types. The compiler's results of the
probes in `tests/sweep/floats/` cover each type; these are the cases that
a change of one definition could break without one.
-/

namespace MojoGrimoireTest.Parse.FloatTypes

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The outcome of a `main` with the statements `ls`, if it parses. -/
private def main (ls : List String) : Option Outcome :=
  (parse ("\n".intercalate ("def main():" :: ls.map ("    " ++ ·)))).toOption.map (run · 100000)

private def prints (ls : List String) (out : List String) : Bool :=
  main ls == some (.finished out)

private def rejects (ls : List String) (e : CheckError) : Bool :=
  main ls == some (.rejected ⟨"main", e⟩)

private def violates (ls : List String) : Bool :=
  (main ls).any (· matches .rejected ⟨_, .violatedConstraint ..⟩)

private def stops (ls : List String) : Bool := (main ls).any (· matches .outside ..)

private def f16 : Ty := .num (.float .float16)
private def f32 : Ty := .num (.float .float32)
private def f64 : Ty := .num (.float .float64)

-- A literal is exact until it takes a type, `Float64` where nothing gives
-- it another: 0.1 + 0.2 rounds once between literals, and three times
-- when one is a variable.
#guard prints ["print(0.1 + 0.2, 1.5, 1e3, .5, 2.)"] ["0.3 1.5 1000.0 0.5 2.0"]
#guard prints ["var x = 0.1", "print(x + 0.2, x + 1, 2 * x)"] ["0.30000000000000004 1.1 0.2"]
#guard prints ["var x: Float32 = 0.1", "print(x, x * 3, Float64(x))"]
  ["0.1 0.3 0.10000000149011612"]
#guard prints ["print(1 / 2, 1.0 // 0.3, -1.5 % 1.0)"] ["0.5 3.0 0.5"]

-- An integer literal takes a floating-point type, and no float literal an
-- integer type.
#guard prints ["var x: Float16 = 65519", "print(x, Float32(16777217))"] ["65504.0 16777216.0"]
#guard violates ["var x: Int8 = 1.0", "print(x)"]
#guard violates ["print(1 < 1.5)"]
#guard prints ["print(1.5 > 1, 3 + 0.5)"] ["True 3.5"]

-- Two types never mix, whichever is on the left.
#guard rejects ["print(Float32(1) + Float64(1))"] (.typeMismatch f32 f64)
#guard rejects ["var n = 1", "print(Float16(1) * n)"] (.typeMismatch f16 .int)
#guard rejects ["var x: Float32 = Float64(1)", "print(x)"] (.typeMismatch f32 f64)

-- Division follows IEEE 754, and a remainder takes the sign of the divisor.
#guard prints ["var z = 0.0", "print(1 / z, -1 / z, z / z, -z)"] ["inf -inf nan -0.0"]
#guard prints ["var a = -7.5", "print(a // 2, a % 2, a % -2, a ** 2, a ** -1)"]
  ["-4.0 0.5 -1.5 56.25 -0.13333333333333333"]

-- NaN is unordered, and differs from itself.
#guard prints ["var z = 0.0", "var n = z / z",
  "print(n == n, n != n, n < 1, n >= 1, not (n < 1))"] ["False True False False True"]

-- Conversions truncate toward zero; a value that does not fit has no
-- settled result, and only the evaluated conversion is outside.
#guard prints ["var x = -2.7", "print(Int(x), Int8(x), Bool(x), Float32(x), Float64(True))"]
  ["-2 -2 True -2.7 1.0"]
#guard stops ["var x = 300.0", "print(Int8(x))"]
#guard prints ["var x = 300.0", "if x < 0:", "    print(Int8(x))", "print(1)"] ["1"]
#guard violates ["var b = True", "print(Float32(b))"]

-- The eight-bit formats compute, and the special ones only multiply.
#guard prints ["var x: Float8_e4m3fn = 1.5", "print(x + x, x * 3)"] ["3.0 4.5"]
#guard prints ["var x: Float8_e8m0fnu = 2.0", "print(x * x)"] ["2**2"]
#guard violates ["var x: Float8_e8m0fnu = 2.0", "print(x + x)"]
#guard violates ["var x: Float4_e2m1fn = 1.0", "_ = -x"]
#guard (main ["var x: Float4_e2m1fn = 1.0", "print(x)"]).any (· matches .rejected ..)

-- An operator that no floating-point type has.
#guard ["x & x", "x << 1", "~x", "x ^ x"].all fun e => violates ["var x = 1.5", s!"print({e})"]

-- The bounds, the default value and the names of a type.
#guard prints ["print(Float64.MAX, Float16.MAX_FINITE, Float32())"] ["inf 65504.0 0.0"]
#guard prints ["var x = 1.5", "print(x.cast[DType.float32](), x.cast[DType.int8]())"] ["1.5 1"]

-- Lists of floats, their literals and the in-place operators.
#guard prints ["var xs: List[Float32] = [1, 2.5]", "xs[0] /= 4", "xs[1] -= 1", "print(xs)"]
  ["[0.25, 1.5]"]
#guard prints ["var x = 2.0", "x += 1", "x *= 1.5", "x //= 2", "x **= 3", "x %= 5", "print(x)"]
  ["3.0"]
#guard violates ["var xs = [1, 2]", "print(xs[0.0])"]

end MojoGrimoireTest.Parse.FloatTypes
