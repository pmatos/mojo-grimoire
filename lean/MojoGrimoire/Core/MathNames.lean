import MojoGrimoire.Core.Syntax

/-!
The functions of `std.math` of which only some results are known (#1824).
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

end MojoGrimoire.Core
