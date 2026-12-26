import MojoGrimoire.Core.Syntax

/-!
The functions of `std.math`, among them those of which only some results are known (#1824).
-/

namespace MojoGrimoire.Core

/-- Those of one number (`MojoGrimoire.Core.ExactMath.one?`). -/
def knownFunctions : List Name :=
  ["exp2", "log2", "log10", "log1p", "expm1", "cbrt", "tan", "asin", "acos", "atan", "sinh", "cosh", "tanh",
   "asinh", "acosh", "atanh"]

/-- Those of two numbers (`MojoGrimoire.Core.ExactMath.two?`). -/
def knownPairFunctions : List Name := ["hypot", "atan2"]

/-- All of them. -/
def knownMath : List Name := knownFunctions ++ knownPairFunctions

/-- The functions of `std.math` that a text of the library declares, as
those of the prelude. Only a program that imports one has it. -/
def mathFunctions : List Name :=
  ["sqrt", "floor", "ceil", "trunc", "copysign", "remainder", "fma", "clamp", "ceildiv",
   "align_up", "align_down", "isclose", "isnan", "isinf", "isfinite", "modf", "frexp", "ldexp",
   "gcd", "lcm", "factorial", "comb", "perm", "exp", "log", "sin", "cos", "nextafter"] ++ knownMath

end MojoGrimoire.Core
