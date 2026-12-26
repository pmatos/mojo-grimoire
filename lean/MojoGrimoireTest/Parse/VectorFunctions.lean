import MojoGrimoire.Driver.Main
import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the functions of numbers on vectors (#1813). Each expected outcome is
the compiler's (the pinned nightly), as `tests/sweep/vector-functions/` records
it.
-/

namespace MojoGrimoireTest.Parse.VectorFunctions

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- The outcome of a program that imports the names `names` of the module
`module` and has the text `rest`. -/
private def outcome (module names rest : String) : Option Outcome :=
  match parseSubset s!"from std.{module} import {names}\n\n\n{rest}" with
  | .ok prog => some (run prog 100000)
  | .error (.rejected r) => some (.rejected r)
  | .error _ => none

/-- The text of a `main` whose body is `body`. -/
private def main (body : List String) : String := "\n".intercalate ("def main():" :: body.map ("    " ++ ·))

/-- What such a program prints when it finishes. -/
private def printed (module names rest : String) : Option (List String) :=
  match outcome module names rest with
  | some (.finished ls) => some ls
  | _ => none

/-- The class of the error of such a program. -/
private def failure (module names rest : String) : Option String :=
  match outcome module names rest with
  | some (.rejected r) => some (CheckError.className r.error)
  | _ => none

/-! # Lane by lane -/
#guard printed "math" "sqrt" (main
    ["print(sqrt(SIMD[DType.float32, 4](2, 3, 4, -1)), sqrt(SIMD[DType.int8, 4](16, 17, 127, -4)))"]) ==
  some ["[1.4142135, 1.7320508, 2.0, nan] [4, 4, 11, 0]"]
#guard printed "math" "isnan, isinf" (main
    ["var v = SIMD[DType.float32, 4](1, 0, -1, 0) / SIMD[DType.float32, 4](0, 0, 0, 1)",
     "print(isnan(v), isinf(v))"]) ==
  some ["[False, True, False, False] [True, False, True, False]"]
#guard printed "math" "modf" (main ["var p = modf(SIMD[DType.float32, 2](1.5, -2.25))", "print(p[0], p[1])"]) ==
  some ["[1.0, -2.0] [0.5, -0.25]"]
#guard printed "bit" "pop_count, rotate_bits_left" (main
    ["print(pop_count(SIMD[DType.uint8, 4](1, 2, 255, 0)))",
     "print(rotate_bits_left[1](SIMD[DType.uint8, 4](1, 5, 255, 129)))"]) ==
  some ["[1, 1, 8, 0]", "[2, 10, 255, 3]"]
#guard printed "math" "sqrt" (main ["print(round(SIMD[DType.int8, 2](127, -5), -1))"]) == some ["[120, -10]"]
#guard printed "math" "sqrt, floor" (main ["var b = Scalar[DType.bool](True)", "print(floor(b), sqrt(b))"]) ==
  some ["True True"]

/-! # Arguments that fill a vector, and those that are one number -/
#guard printed "math" "clamp, ldexp" (main
    ["print(clamp(SIMD[DType.int32, 4](5, -7, 2, 1), 0, 3), ldexp(SIMD[DType.float32, 2](1.5, -2.25), 3))"]) ==
  some ["[3, 0, 2, 1] [12.0, -18.0]"]
#guard printed "math" "isclose" (main
    ["print(isclose(SIMD[DType.float64, 2](1, 2), SIMD[DType.float64, 2](1.1, 3), atol=0.5))"]) ==
  some ["[True, False]"]
#guard printed "math" "fma"
    ("def f(mut v: SIMD[DType.int32, 2]) -> SIMD[DType.int32, 2]:\n    v[0] = 9\n    return v\n\n\n" ++
      main ["var v = SIMD[DType.int32, 2](1, 2)", "print(fma(v, f(v), v))"]) ==
  some ["[90, 6]"]
#guard printed "math" "sqrt"
    ("def f[dt: DType, W: Int](x: SIMD[dt, W]) -> SIMD[dt, W]:\n    return sqrt(x)\n\n\n" ++
      main ["print(f[DType.int32, 2](SIMD[DType.int32, 2](10, 4)))"]) ==
  some ["[3, 2]"]

/-! # The hash -/
#guard printed "math" "sqrt" (main
    ["print(hash(SIMD[DType.int8, 2](-1, 2)), hash(SIMD[DType.uint8, 2](255, 2)))",
     "print(hash(SIMD[DType.float16, 2](0.0, -0.0)), hash(SIMD[DType.uint256, 2](1, 2)))"]) ==
  some ["2679136096998925462 2679136096998925462", "4666323910194780317 2200233357873539244"]

/-! # Calls that fit none, and numbers that a function is not defined on -/
#guard failure "math" "gcd" (main ["print(gcd(SIMD[DType.int, 2](17, 4), SIMD[DType.int, 2](17, 4)))"]) ==
  some "noMatchingInit"
#guard failure "bit" "log2_ceil" (main ["print(log2_ceil(SIMD[DType.uint32, 2](1, 5)))"]) == some "typeMismatch"
#guard failure "math" "copysign" (main ["print(copysign(2.0, SIMD[DType.float32, 4](1)))"]) == some "typeMismatch"
#guard failure "math" "exp" (main ["print(exp(SIMD[DType.int32, 2](1, 2)))"]) == some "noMatchingInit"
#guard failure "math" "log" ("def f(x: SIMD[DType.int32, 2]):\n    print(log(x))\n\n\n" ++ main ["print(1)"]) ==
  some "violatedConstraint"
#guard failure "math" "fma" (main ["var b = SIMD[DType.bool, 2](True, False)", "print(fma(b, b, b))"]) ==
  some "violatedConstraint"
#guard printed "math" "fma" ("def f(b: SIMD[DType.bool, 2]):\n    print(fma(b, b, b))\n\n\n" ++ main ["print(1)"]) ==
  some ["1"]

end MojoGrimoireTest.Parse.VectorFunctions
