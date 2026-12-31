import MojoGrimoire.Parse.JoinedFiles
import MojoGrimoire.Interp.Run

/-!
Tests of the complex numbers of `std.complex` (#2507). Each expected outcome is the
compiler's (the pinned nightly), as `tests/sweep/complex/` and
`tests/sweep/complex-forms/` record it.
-/

namespace MojoGrimoireTest.Parse.ComplexNumbers

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- What a program whose `main` has the body `body` does; `none` when it is not read. -/
private def outcome (body : List String) (names := "ComplexFloat32, ComplexFloat64, ComplexScalar, ComplexSIMD, abs") :
    Option Outcome :=
  let source := "\n".intercalate (s!"from std.complex import {names}" :: "def main():" ::
    "    var c = ComplexFloat64(3, 4)" :: "    var d = ComplexFloat64(1, -2)" :: body.map ("    " ++ ·))
  match joinFiles ⟨[(["main"], .file source)], ["main"]⟩ with
  | .error _ => none
  | .ok joined => match joined.parse with
    | .ok prog => some (run prog 100000)
    | .error (.rejected r) => some (.rejected r)
    | .error _ => none

/-- The error of the program that prints `e`. -/
private def rejection (e : String) : Option CheckError :=
  match outcome [s!"print({e})"] with
  | some (.rejected r) => some r.error
  | _ => none

-- One program for all that is valid, since the text of the struct is read for each.
#guard outcome [
    "print(c + d, c - d, c * d, c / d, -c)",
    "print(c * 2, 2 * c, c * [2], c.conj(), c.squared_norm(), c.norm(), abs(c))",
    "print(c.fma(d, c), c.squared_add(d), c == d, c != d, ComplexFloat64(3), repr(c))",
    -- One product of a sum is not rounded: the last digit differs from that of a rounded step.
    "print(ComplexFloat64(0.1, 0.3) * ComplexFloat64(0.3, 0.1))",
    "print(ComplexSIMD[DType.float32, 2]([1, 2], 3) * ComplexSIMD[DType.float32, 2](0, 1))",
    "print(ComplexSIMD[DType.int8, 2](from_interleaved=[1, 2, 3, 4]), ComplexSIMD[DType.int8, 2](from_deinterleaved=[1, 2, 3, 4]))",
    "comptime n = ComplexFloat64(3, 4).norm()",
    "c *= d",
    "print(n, c)"] ==
  some (.finished [
    "4.0 + 2.0i 2.0 + 6.0i 11.0 + -2.0i -1.0 + 2.0i -3.0 + -4.0i",
    "6.0 + 8.0i 6.0 + 8.0i 6.0 + 8.0i 3.0 + -4.0i 25.0 5.0 5.0",
    "14.0 + 2.0i -6.0 + 22.0i False True 3.0 ComplexSIMD[float64, 1](3.0 + 4.0i)",
    "1.6653345369377347e-18 + 0.09999999999999999i",
    "[-3.0 + 1.0i, -3.0 + 2.0i]",
    "[1 + 2i, 3 + 4i] [1 + 3i, 2 + 4i]",
    "5.0 11.0 + -2.0i"])

-- A program that does not import the struct cannot name it.
#guard outcome ["print(`ComplexSIMD__std`(1))"] "ComplexFloat64" matches some (.rejected ⟨_, .unknownVariable _⟩)
#guard (Name.unwritten "abs").toList.contains (Name.hidden '\n')

-- Nothing converts to a complex number, and `*` has two forms.
#guard rejection "c + 1.0" matches some (.typeMismatch ..)
#guard rejection "c * Int(2)" matches some (.noMatchingMethod ..)
#guard rejection "c * {2}" matches some (.ambiguousCall ..)

-- `abs` of the package hides that of the prelude, which takes no complex number.
#guard rejection "abs(-3)" matches some (.typeMismatch ..)
#guard outcome ["print(abs(c))"] "ComplexFloat64" matches some (.rejected ⟨_, .typeMismatch ..⟩)

-- The norm of integers, and at compile time one that is not finite.
#guard rejection "ComplexScalar[DType.int32](3, 4).norm()" matches some (.violatedConstraint ..)
#guard outcome ["comptime n = ComplexFloat64(1e200, 1e200).norm()", "print(n)"] matches some (.rejected ⟨_, .failedEvaluation⟩)

end MojoGrimoireTest.Parse.ComplexNumbers
