import MojoGrimoire.Check.NumberCalls
import MojoGrimoire.Core.Tuple
import MojoGrimoire.Core.Vector
import MojoGrimoire.Print.Type

/-!
What the functions of `std.math` and `std.bit` take and give (#1824, #1813).

A function of numbers is one of vectors too. Each lane of its result is what
the function gives for the numbers in the same lane of its arguments, so one
table says what it takes for both: a number is a vector of one lane here. A
tolerance or a count is a number beside vectors too. The divisors, factorials
and choices, which are functions of `Int`, take no vector.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What a function of numbers takes for one parameter: a vector of the type of
the first argument, one of as many lanes of the type `t`, or a value of the
type `t` whatever the first argument is. -/
inductive MathParam where
  | same
  | lanes (t : NumTy)
  | value (t : Ty)

/-- What a function of numbers gives: a vector of the type of the first
argument, two of them, or a truth value for each lane. -/
inductive MathResult where
  | same
  | pair
  | truth

/-- The type of a tuple of two vectors `v`. -/
def pairTy (v : VectorTy) : Ty :=
  let t := Print.tyText v.ty
  .struct (tupleName [t, t])

/-- The parameters and the result of the function `f` of numbers. `round` is
the one that takes the number of digits to keep. -/
def mathShape? (f : Name) : Option (List MathParam × MathResult) :=
  match f with
  | "sqrt" | "floor" | "ceil" | "trunc" | "exp" | "log" | "sin" | "cos" => some ([.same], .same)
  | "copysign" | "nextafter" | "remainder" | "ceildiv" | "align_up" | "align_down" => some ([.same, .same], .same)
  | "fma" | "clamp" => some ([.same, .same, .same], .same)
  | "isclose" => some ([.same, .same] ++ mathSig.closeness.map .value, .truth)
  | "isnan" | "isinf" | "isfinite" => some ([.same], .truth)
  | "modf" | "frexp" => some ([.same], .pair)
  | "ldexp" => some ([.same, .lanes (.int .int32)], .same)
  | "round" | "rotate_bits_left" | "rotate_bits_right" => some ([.same, .value .int], .same)
  | f =>
    if knownPairFunctions.contains f then some ([.same, .same], .same)
    else if knownMath.contains f || bitFunctions.contains f then some ([.same], .same) else none

/-- The types of the parameters and of the result of the function `f` of
numbers for vectors of the type `v`. -/
def mathTypes? (f : Name) (v : VectorTy) : Option (List Ty × Ty) :=
  (mathShape? f).map fun (ps, r) =>
    (ps.map fun
      | .same => v.ty
      | .lanes t => VectorTy.ty ⟨t, v.length⟩
      | .value t => t,
     match r with
      | .same => v.ty
      | .pair => pairTy v
      | .truth => if v.length == 1 then .bool else v.mask.ty)

/-- Whether the function `f` of numbers is defined on numbers of the type `t`. -/
def mathTakes (f : Name) (t : NumTy) : Bool :=
  let float := t matches .float _
  match f with
  | "sqrt" | "floor" | "ceil" | "trunc" | "clamp" | "isnan" | "isinf" | "isfinite" => float || t.isInt || t == .bool
  | "copysign" | "ceildiv" | "fma" | "modf" | "round" => float || t.isInt
  | "align_up" | "align_down" => t.isInt
  | "nextafter" => t == .float .float32 || t == .float .float64
  | f => if bitFunctions.contains f then t.isInt else float

/-- Whether the function `f` of numbers states the numbers that it is defined
on as a condition on its instances, so that a call with others is an error of
the program only where it is instantiated. The other functions state it in
their declaration. -/
def mathConstrains (f : Name) : Bool :=
  ["copysign", "nextafter", "ceildiv", "fma", "modf", "round", "isclose"].contains f || bitFunctions.contains f

/-- Whether the function `f` of numbers takes vectors of several lanes. -/
def mathOnVectors (f : Name) : Bool := (mathShape? f).isSome && f != "log2_ceil"

end MojoGrimoire.Check
