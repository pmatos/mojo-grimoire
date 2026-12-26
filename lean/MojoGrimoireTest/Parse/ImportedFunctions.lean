import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the functions of `std.math` and the asserts of `std.testing` (#1824).
Each expected outcome is the compiler's (the pinned nightly), as
`tests/sweep/math/` and `tests/sweep/asserts/` record it.
-/

namespace MojoGrimoireTest.Parse.ImportedFunctions

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The program that imports the names `xs` from the module `m`, with a
`main` that can raise and whose body is `body`. -/
private def program (m xs : String) (body : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate (s!"from {m} import {xs}" :: "def main() raises:" :: body.map ("    " ++ ·)))

/-- What such a program does; `none` when it is not read. -/
private def outcome (m xs : String) (body : List String) : Option Outcome :=
  match program m xs body with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- What a program that imports `xs` from `std.math` prints for `e`. -/
private def shown (xs e : String) : Option (List String) :=
  match outcome "std.math" xs [s!"print({e})"] with
  | some (.finished ls) => some ls
  | _ => none

/-- What a program with an assert that does not hold, `call`, prints of the
error. -/
private def failure (xs call : String) : Option (List String) :=
  match outcome "std.testing" xs ["try:", "    " ++ call, "except er:", "    print(er)"] with
  | some (.finished ls) => some ls
  | _ => none

/-- The error of a program that imports `xs` from `m` and prints `e`, of the checker or of its
compile-time code. -/
private def rejection (m xs e : String) : Option CheckError :=
  match program m xs [s!"print({e})"] with
  | .ok prog => match checkProgram prog with
    | .error r => some r.error
    | .ok () => none
  | .error (.rejected r) => some r.error
  | .error _ => none

-- Exact functions of floating-point numbers, rounded once.
#guard shown "sqrt" "sqrt(2.0), sqrt(-1.0), sqrt(-0.0), sqrt(Float32(3)), sqrt(17), sqrt(-4)"
  == some ["1.4142135623730951 nan -0.0 1.7320508 4 0"]
#guard shown "floor, ceil, trunc" "floor(-0.5), ceil(-0.5), trunc(-1.5), ceil(1e-300), floor(UInt8(3))"
  == some ["-1.0 -0.0 -1.0 1.0 3"]
#guard shown "copysign" "copysign(3.0, -0.0), copysign(3, -1), copysign(-5, 0), copysign(UInt8(3), UInt8(200))"
  == some ["-3.0 -3 5 3"]
#guard shown "remainder" "remainder(5.0, 2.0), remainder(7.0, 2.0), remainder(-6.0, 3.0), remainder(1.0, 0.0)"
  == some ["1.0 -1.0 -0.0 nan"]

-- The lower bound of `clamp` wins.
#guard shown "clamp" "clamp(5, 1, 3), clamp(0, 1, 3), clamp(2, 3, 1), clamp(Float32(2.5), 0, 1)" == some ["3 1 3 1.0"]

-- Integers.
#guard shown "ceildiv, align_up, align_down" "ceildiv(7, 2), ceildiv(-7, 2), ceildiv(7, 0), align_up(7, 4), align_down(7, 4)"
  == some ["4 -3 0 8 4"]
#guard shown "gcd, lcm" "gcd(), gcd(-12), gcd(12, 18), gcd(12, 18, 8), lcm(), lcm(4, 6), lcm(0, 3)" == some ["0 -12 6 2 1 12 0"]
#guard shown "factorial, comb, perm" "factorial(20), comb(62, 31), comb(2, 3), perm(5, 2), perm(5), perm(2, 3)"
  == some ["2432902008176640000 465428353255261088 0 20 120 0"]

-- The parts of a number, and the constants.
#guard shown "modf, frexp, ldexp" "modf(-2.0), modf(7), frexp(0.0), frexp(Float32(8)), ldexp(1.5, 3)"
  == some ["(-2.0, -0.0) (7, 0) (0.0, 0.0) (0.5, 4.0) 12.0"]
#guard shown "pi, tau" "pi, Float32(tau)" == some ["3.141592653589793 6.2831855"]
#guard shown "isclose, isnan" "isclose(1.0, 1.0 + 1e-7), isclose(1.0, 1.1), isnan(3)" == some ["True False False"]

#guard shown "isclose" "isclose(1.0, 1.1, atol=0.2), isclose(1.0, 1.1, rtol=0.05), isclose(b=1.0, a=1.1, rtol=0.1)"
  == some ["True False True"]
#guard shown "sqrt, perm, comb" "sqrt(x=4.0), perm(n=5), comb(k=2, n=5)" == some ["2.0 120 10"]

-- Calls that do not fit.
#guard rejection "std.math" "isclose" "isclose(1.0, 1.1, 0.2)" matches some (.arityMismatch ..)
#guard rejection "std.math" "isclose" "isclose(1.0, 1.1, atol=\"a\")" matches some (.typeMismatch ..)
#guard rejection "std.math" "sqrt" "sqrt(value=4.0)" matches some (.arityMismatch ..)
#guard rejection "std.math" "gcd" "gcd(m=4, n=6)" matches some (.noMatchingInit _)
#guard rejection "std.math" "sqrt" "sqrt(True)" matches some (.typeMismatch ..)
#guard rejection "std.math" "remainder" "remainder(7, 2)" matches some (.violatedConstraint ..)
#guard rejection "std.math" "remainder" "remainder(7)" matches some (.arityMismatch ..)
#guard rejection "std.math" "remainder" "remainder(7, \"a\")" matches some (.typeMismatch ..)
#guard rejection "std.math" "ceildiv" "ceildiv(\"a\", 1)" matches some (.noMatchingInit _)
#guard rejection "std.math" "sqrt" "floor(2.0)" matches some (.unknownVariable "floor")

-- Asserts.
#guard outcome "std.testing" "assert_equal, assert_true" ["assert_equal(1, 1)", "assert_true(\"a\")"] matches some (.finished [])
#guard failure "assert_equal" "assert_equal(1, 2, \"why\")"
  == some ["At ?.mojo:4:21: AssertionError: `left == right` comparison failed:", "   left: 1", "  right: 2", "  reason: why"]
#guard rejection "std.testing" "assert_false" "assert_false([1])" matches some (.typeMismatch ..)
#guard failure "assert_false" "assert_false(1)" == some ["At ?.mojo:4:21: AssertionError: condition was unexpectedly True"]
#guard failure "assert_almost_equal" "assert_almost_equal(0.5, 0.75)"
  == some ["At ?.mojo:4:28: AssertionError: 0.5 is not close to 0.75 with a diff of 0.25"]
-- A message by its name, and tolerances with and without one.
#guard failure "assert_almost_equal" "assert_almost_equal(0.5, 0.75, atol=0.125, msg=\"m\")"
  == some ["At ?.mojo:4:28: AssertionError: 0.5 is not close to 0.75 with a diff of 0.25 (m)"]
#guard failure "assert_almost_equal" "assert_almost_equal(0.5, 0.75, \"\", rtol=0.125)"
  == some ["At ?.mojo:4:28: AssertionError: 0.5 is not close to 0.75 with a diff of 0.25"]
#guard failure "assert_true" "assert_true(msg=\"a\", val=False)" == some ["At ?.mojo:4:20: AssertionError: a"]
-- `None` is the place of the call. `assert_not_equal` has one declaration, `assert_equal` more.
#guard failure "assert_true" "assert_true(False, location=None)" ==
  some ["At ?.mojo:4:20: AssertionError: condition was unexpectedly False"]
#guard rejection "std.testing" "assert_not_equal" "assert_not_equal(1, 2, location=3)" matches some (.typeMismatch ..)
#guard rejection "std.testing" "assert_equal" "assert_equal(1, 1, location=3)" matches some (.noMatchingInit _)
#guard rejection "std.testing" "assert_almost_equal" "assert_almost_equal(1.0, 1.1, 0.2)" matches some (.typeMismatch ..)
#guard rejection "std.testing" "assert_equal" "assert_equal(\"a\", 1)" matches some (.noMatchingInit _)

end MojoGrimoireTest.Parse.ImportedFunctions
