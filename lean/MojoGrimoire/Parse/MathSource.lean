import MojoGrimoire.Check.NumberCalls

/-!
The text of the functions of `std.math` (#1824), in the language itself.

They are written as those of the prelude are (`functionSource`): `F` stands
for the name of the function and `T` for the type of its first argument. A
program sees them only when it imports them.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- A function of one number that has one exact result, `g`, such as the
square root. -/
def exactSource (g : String) : String := "
def F(value: T) -> T:
    return " ++ g ++ "(value)
"

/-- `floor`, `ceil` and `trunc` of an integer, which is whole, and the square
root of a boolean scalar, which is itself. -/
def wholeSource : String := "
def F(value: T) -> T:
    return value
"

/-- A function of two numbers that has one exact result, `g`. -/
def exactPairSource (g : String) : String := "
def F(x: T, y: T) -> T:
    return " ++ g ++ "(x, y)
"

/-- `copysign` of two integers: the first, negated when the signs differ. -/
def copySignSource : String := "
def F(magnitude: T, sign: T) -> T:
    if (magnitude < 0) != (sign < 0):
        return 0 - magnitude
    return magnitude
"

/-- `fma` of three integers. For floating-point numbers the product and the
sum are rounded once. -/
def fmaSource (float : Bool) : String :=
  if float then "
def F(a: T, b: T, c: T) -> T:
    return Fma(a, b, c)
" else "
def F(a: T, b: T, c: T) -> T:
    return a * b + c
"

/-- `clamp`: the greater of the lower bound and of what is less, the value or
the upper bound. A NaN loses against a number. -/
def clampSource : String := "
def F(val: T, lower_bound: T, upper_bound: T) -> T:
    var top = upper_bound
    if val == val and (upper_bound != upper_bound or val < upper_bound):
        top = val
    if top == top and (lower_bound != lower_bound or top > lower_bound):
        return top
    return lower_bound
"

/-- `ceildiv`: the quotient rounded up. -/
def ceildivSource (float : Bool) : String :=
  if float then "
def F(numerator: T, denominator: T) -> T:
    return Ceil(numerator / denominator)
" else "
def F(numerator: T, denominator: T) -> T:
    if denominator == 0:
        return T(0)
    var quotient = numerator // denominator
    if numerator % denominator != 0:
        quotient += 1
    return quotient
"

/-- `align_up`, or `align_down` when `down` holds: the quotient rounded up or
down, times the divisor. -/
def alignSource (down : Bool) : String := "
def F(value: T, alignment: T) -> T:
    if alignment == 0:
        return T(0)
    var quotient = value // alignment
" ++ (if down then "" else "    if value % alignment != 0:\n        quotient += 1\n") ++
"    return quotient * alignment
"

/-- `isclose`: two numbers that are equal, or whose difference is within one
of two tolerances. -/
def iscloseSource : String := "
def F(a: T, b: T, rtol: Float64, atol: Float64, equal_nan: Bool) -> Bool:
    if a == b:
        return True
    if equal_nan and a != a and b != b:
        return True
    if a - a != 0 or b - b != 0:
        return False
    var gap = a - b
    if gap < 0:
        gap = 0 - gap
    var size = a
    if size < 0:
        size = 0 - size
    var other = b
    if other < 0:
        other = 0 - other
    if other > size:
        size = other
    return gap <= T(rtol) * size or gap <= T(atol)
"

/-- `isnan`, `isinf` and `isfinite`: a NaN is not itself, and only a finite
number less itself is zero. A boolean scalar is finite. -/
def kindSource (g : Name) (truth : Bool) : String :=
  if truth then s!"def F(val: T) -> Bool:\n    return {if g == "isfinite" then "True" else "False"}\n" else
  let test := match g with
    | "isnan" => "val != val"
    | "isinf" => "val == val and val - val != 0"
    | _ => "val - val == 0"
  s!"def F(val: T) -> Bool:\n    return {test}\n"

/-- `modf`: the whole part and the rest, which keeps the sign of the
number. -/
def modfSource (float : Bool) : String :=
  if float then "
def F(x: T) -> Pair:
    var whole = Trunc(x)
    return (whole, CopySign(x - whole, x))
" else "
def F(x: T) -> Pair:
    return (x, T(0))
"

/-- `frexp`: a fraction from a half up to 1, and the exponent of the power of
two that it takes. -/
def frexpSource : String := "
def F(x: T) -> Pair:
    return (Fraction(x), Exponent(x))
"

/-- `ldexp`: a number times a power of two. -/
def ldexpSource : String := "
def F(x: T, exp: Int32) -> T:
    return Scale(x, exp)
"

/-- The steps of Euclid's algorithm that make `x` the greatest common divisor
of `x` and `y`, indented by `pad`. -/
def gcdSteps (pad y : String) : String :=
  String.join (["while " ++ y ++ " != 0:", "    var rest = x % " ++ y, "    x = " ++ y, "    " ++ y ++ " = rest",
    "if x < 0:", "    x = 0 - x"].map fun l => pad ++ l ++ "\n")

/-- The steps that make `x` the least common multiple of `x` and `y`,
indented by `pad`. -/
def lcmSteps (pad y : String) : String :=
  let u := "d" ++ y
  let keep := ["var " ++ u ++ " = x", "var m" ++ y ++ " = " ++ y].map (pad ++ · ++ "\n")
  let last := ["if x != 0:", "    x = " ++ u ++ " // x * m" ++ y, "if x < 0:", "    x = 0 - x"].map (pad ++ · ++ "\n")
  String.join keep ++ gcdSteps pad y ++ String.join last

/-- `gcd`, or `lcm` when `least` holds, of `n` integers. The only one is its
own greatest common divisor, also when it is negative. -/
def divisorSource (least : Bool) (n : Nat) : String :=
  let params := ", ".intercalate ((List.range n).map fun k => s!"a{k}: T")
  let steps := if least then lcmSteps else gcdSteps
  let first := if least then "    if x < 0:\n        x = 0 - x\n" else ""
  s!"def F({params}) -> T:\n    var x = a0\n" ++ first ++
    String.join (((List.range n).drop 1).map fun k => s!"    var y{k} = a{k}\n" ++ steps "    " s!"y{k}") ++
    "    return x\n"

/-- `gcd`, or `lcm` when `least` holds, of the elements of a list. -/
def divisorListSource (least : Bool) : String :=
  "def F(values: T) -> Int:\n    if len(values) == 0:\n        return " ++ (if least then "1" else "0") ++
  "\n    var x = values[0]\n" ++ (if least then "    if x < 0:\n        x = 0 - x\n" else "") ++
  "    for i in range(1, len(values)):\n        var y = values[i]\n" ++
  (if least then lcmSteps else gcdSteps) "        " "y" ++ "    return x\n"

/-- `factorial`. Outside 0 to 20 the result is undefined, and the call ends
the program as a negative power of an integer does. -/
def factorialSource : String := "
def F(n: T) -> T:
    if n < 0 or n > 20:
        return T(2) ** -1
    var result = 1
    for i in range(2, n + 1):
        result *= i
    return result
"

/-- `perm`: the choices of `k` of `n` things, in order. Of a negative number
the result is undefined (`factorialSource`). -/
def permSource : String := "
def F(n: T, k: T) -> T:
    if n < 0 or (k < 0 and n > 20):
        return T(2) ** -1
    var count = k
    if k < 0:
        count = n
    if count > n:
        return 0
    var result = 1
    for i in range(count):
        result *= n - i
    return result
"

/-- `comb`: the choices of `k` of `n` things. A result that does not fit is
undefined (`factorialSource`). -/
def combSource : String := "
def F(n: T, k: T) -> T:
    if k > n:
        return 0
    var count = k
    if n - k < k:
        count = n - k
    var result = 1
    for i in range(1, count + 1):
        var next = n - count + i
        if result // i > 9223372036854775807 // next:
            return T(2) ** -1
        result = result // i * next + result % i * next // i
        if result < 0:
            return T(2) ** -1
    return result
"

/-- A sine or a cosine, `g`, which has a result where `Has` followed by `g`
holds. -/
def sineSource (g : String) : String := "
def F(value: T) -> T:
    if not Has" ++ g ++ "(value):
        _outside(\"a sine or a cosine whose last digit the library of the machine decides\")
    return " ++ g ++ "(value)
"

/-- A function, `g`, of which only some results are known: those for which `Has` followed
by `g` holds. Its parameters are `ps`. -/
def knownSource (g : String) (ps : List String) : String :=
  let args := ", ".intercalate ps
  "
def F(" ++ ", ".intercalate (ps.map (· ++ ": T")) ++ ") -> T:
    if not Has" ++ g ++ "(" ++ args ++ "):
        _outside(\"a result whose last digits the library of the machine decides\")
    return " ++ g ++ "(" ++ args ++ ")
"

/-- The text of the function `g` of `std.math` for arguments of the types
`ts`, if it takes them. -/
def mathSource (g : Name) (ts : List Ty) : Option String :=
  let float := (ts.headD .unknown) matches .num (.float _)
  let truth := (ts.headD .unknown) matches .num .bool
  match g with
  | "sqrt" => some (if float then exactSource "Sqrt" else if truth then wholeSource else exactSource "Root")
  | "floor" | "ceil" | "trunc" => some (if float then exactSource g.capitalize else wholeSource)
  | "exp" | "log" => some (exactSource g.capitalize)
  | "sin" | "cos" => some (sineSource g.capitalize)
  | "copysign" => some (if float then exactPairSource "CopySign" else copySignSource)
  | "remainder" => some (exactPairSource "Remainder")
  | "nextafter" => some (exactPairSource "Next")
  | "fma" => some (fmaSource float)
  | "clamp" => some clampSource
  | "ceildiv" => some (ceildivSource float)
  | "align_up" | "align_down" => some (alignSource (g == "align_down"))
  | "isclose" => some iscloseSource
  | "isnan" | "isinf" | "isfinite" => some (kindSource g truth)
  | "modf" => some (modfSource float)
  | "frexp" => some frexpSource
  | "ldexp" => some ldexpSource
  | "gcd" | "lcm" => some (if ts.length == 1 && !ts.contains .int then divisorListSource (g == "lcm")
      else divisorSource (g == "lcm") ts.length)
  | "factorial" => some factorialSource
  | "perm" => some permSource
  | "comb" => some combSource
  | _ =>
    if knownPairFunctions.contains g then some (knownSource g.capitalize ["a", "b"])
    else if knownFunctions.contains g then some (knownSource g.capitalize ["x"]) else none

/-- The names that the texts here have for the functions of numbers
(`numberFunctions`). -/
def exactNames : List (Name × Name) :=
  [("Floor", "floor"), ("Ceil", "ceil"), ("Sqrt", "sqrt"), ("Root", "root"), ("Fma", "fma"),
   ("CopySign", "copysign"), ("Remainder", "remainder"), ("Next", "next"), ("Fraction", "fraction"),
   ("Exponent", "exponent"), ("Scale", "scale"), ("Exp", "exp"), ("Log", "log"), ("Sin", "sin"),
   ("Cos", "cos"), ("HasSin", "hassin"), ("HasCos", "hascos")] ++
    knownMath.flatMap fun g => [(g.capitalize, g), ("Has" ++ g.capitalize, "has" ++ g)]

end MojoGrimoire.Parse
