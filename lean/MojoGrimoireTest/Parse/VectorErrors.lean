import MojoGrimoire.Driver.Main
import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the errors of programs with vectors (#1813). Each expected outcome is
the compiler's (the pinned nightly), as `tests/sweep/simd/` records it. A
constraint whose message has no class yet is a violated one here.
-/

namespace MojoGrimoireTest.Parse.VectorErrors

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- The outcome of a `main` whose body is `body`. -/
private def outcome (body : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate ("def main():" :: body.map ("    " ++ ·))) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The class of the error of a `main` whose body is `body`. -/
private def failure (body : List String) : Option String :=
  match outcome body with
  | some (.rejected r) => some (CheckError.className r.error)
  | _ => none

/-! # Constructions that fit none -/
#guard failure ["var x = SIMD(1, 2, 3, 4)", "print(x)"] == some "noMatchingInit"
#guard failure ["var x: SIMD[DType.int32, 4] = [1]", "print(x)"] == some "noMatchingInit"
#guard failure ["var x: SIMD[DType.int32, 4] = [1, 2]", "print(x)"] == some "noMatchingInit"
#guard failure ["var x = SIMD[DType.int32, 4]([1, 2, 3, 4])", "print(x)"] == some "noMatchingInit"
#guard failure ["var s: Int16 = 9", "var x = SIMD[DType.int32, 2](s, s)", "print(x)"] == some "noMatchingInit"
#guard failure ["var s = 9", "var x = SIMD[DType.int32, 2](s, 4)", "print(x)"] == some "noMatchingInit"
#guard failure
    ["var v = SIMD[DType.int16, 4](1, 2, 3, -4)",
     "print(SIMD[DType.int16, 8](v))"] ==
  some "noMatchingInit"
#guard failure ["print(SIMD[DType.int32, 2](True, False))"] == some "noMatchingInit"
#guard failure ["print(SIMD[DType.int32, 2](\"1\"))"] == some "noMatchingInit"
#guard failure
    ["var a = SIMD[DType.int32, 2](1)",
     "print(SIMD[DType.int32, 4](a, a))"] ==
  some "noMatchingInit"
#guard failure ["print(SIMD[DType.int32, 2](fill=1))"] == some "noMatchingInit"
#guard failure ["var v: SIMD[DType.int32, 2] = [[1, 2], [3, 4]]", "print(v)"] == some "noMatchingInit"
#guard failure ["var v = SIMD[DType.int32, 2](1, 5)", "print(min(3, v))"] == some "noMatchingInit"
#guard failure
    ["var v = SIMD[DType.int32, 2](1, 5)",
     "var n = 5",
     "print(max(v, n))"] ==
  some "noMatchingInit"

/-! # Values of another type -/
#guard failure ["var s = 9", "var x: SIMD[DType.int32, 4] = s", "print(x)"] == some "typeMismatch"
#guard failure ["var s: Int16 = 9", "var x: SIMD[DType.int32, 4] = s", "print(x)"] == some "typeMismatch"
#guard failure
    ["var a = SIMD[DType.int32, 2](1, -2)",
     "var b: SIMD[DType.int64, 2] = a"] ==
  some "typeMismatch"
#guard failure
    ["var v = SIMD[DType.int32, 4](1, 2, 3, 4)",
     "var x: Int = v[0]",
     "print(x)"] ==
  some "typeMismatch"
#guard failure
    ["var v = SIMD[DType.int32, 4](1, 2, 3, 4)",
     "var i: Int8 = 2",
     "print(v[i])"] ==
  some "typeMismatch"
#guard failure
    ["var v = SIMD[DType.int32, 4](1, 2, 3, 4)",
     "var n = 5",
     "v[0] = n",
     "print(v)"] ==
  some "typeMismatch"
#guard failure ["var a = SIMD[DType.int32, 2](1, 0)", "var b: Bool = a", "print(b)"] == some "typeMismatch"
#guard failure ["print(SIMD[DType.int32, 4](1) == SIMD[DType.int32, 2](1))"] == some "typeMismatch"
#guard failure
    ["var a = SIMD[DType.int32, 2](1, 2)",
     "print(a.lt(SIMD[DType.int16, 2](1, 2)))"] ==
  some "typeMismatch"
#guard failure ["var v = SIMD[DType.int32, 2](1, 2)", "v = SIMD[DType.int32, 4](1)"] == some "typeMismatch"
#guard failure ["var v = SIMD[DType.int32, 2](1, 2)", "var s: Int32 = v"] == some "typeMismatch"
#guard failure ["var s: Int32 = 3", "s += SIMD[DType.int32, 2](3, 3)"] == some "typeMismatch"
#guard failure ["var v = SIMD[DType.float32, 2](3, 1)", "print(v[0] + Float64(1))"] == some "typeMismatch"
#guard failure ["var b = True", "var v: SIMD[DType.int32, 2] = b", "print(v)"] == some "typeMismatch"
#guard failure
    ["var m = SIMD[DType.bool, 4](True, False, True, False)",
     "print(m.select(SIMD[DType.int32, 2](1), SIMD[DType.int32, 2](1)))"] ==
  some "typeMismatch"
#guard failure
    ["var a = SIMD[DType.int32, 4](1, 2, 3, 4)",
     "print(a.insert[offset=1](9))"] ==
  some "typeMismatch"

/-! # Members and calls -/
#guard failure ["var v = SIMD[DType.int32, 4](1, 2, 3, 4)", "print(v.size)"] == some "unknownAttribute"
#guard failure ["var v = SIMD[DType.int32, 2](1, 2)", "print(v.foo())"] == some "unknownAttribute"
#guard failure ["var v = SIMD[DType.int32, 2](1, 2)", "print(v(0))"] == some "missingMethod"
#guard failure ["var v = SIMD[DType.int32, 2](1, 2)", "print(v[0, 1])"] == some "arityMismatch"
#guard failure ["var a = SIMD[DType.int32, 4](1, -2, 300, 4)", "print(a.cast())"] == some "arityMismatch"

/-! # Constraints -/
#guard failure ["var x: SIMD[DType.int32, 4] = 1.5", "print(x)"] == some "violatedConstraint"
#guard failure
    ["var v = SIMD[DType.int8, 4](1, 2, 3, 4)",
     "v[0] = 1.5",
     "print(v)"] ==
  some "violatedConstraint"
#guard failure ["var v: SIMD[DType.int32, 2] = [1, 2.5]", "print(v)"] == some "violatedConstraint"
#guard failure
    ["print(SIMD[DType.bool, 4](True, False, True, True).reduce_add())"] ==
  some "violatedConstraint"
#guard failure ["var a = SIMD[DType.float32, 2](1)", "print(a << 1)"] == some "violatedConstraint"
#guard failure ["var a = SIMD[DType.float32, 2](1)", "print(a & 1)"] == some "violatedConstraint"
#guard failure
    ["print(SIMD[DType.bool, 2](fill=True) + SIMD[DType.bool, 2](fill=True))"] ==
  some "violatedConstraint"
#guard failure ["print(-SIMD[DType.bool, 2](fill=True))"] == some "violatedConstraint"
#guard failure ["print(SIMD[DType.int32, 2](1) + 1.5)"] == some "violatedConstraint"
#guard failure ["print(SIMD[DType.bool, 2](1) // 1)"] == some "violatedConstraint"
#guard failure ["var a = SIMD[DType.bool, 2](True, False)", "print(a.fma(a, a))"] == some "violatedConstraint"
#guard failure
    ["var a = SIMD[DType.bool, 2](True, False)",
     "print(divmod(a, a))"] ==
  some "violatedConstraint"

/-! # Constraints whose message has no class yet -/
#guard failure ["print(SIMD[DType.int32, 3](1))"] == some "violatedConstraint"
#guard failure ["print(SIMD[DType.int32, 0](1))"] == some "violatedConstraint"
#guard failure ["print(SIMD[DType.bool, 4](True))"] == some "violatedConstraint"
#guard failure ["var x: SIMD[DType.bool, 4] = True", "print(x)"] == some "violatedConstraint"
#guard failure ["var b = True", "print(SIMD[DType.int32, 2](b))"] == some "violatedConstraint"
#guard failure ["var a = SIMD[DType.int32, 4](1, 2, 3, 4)", "print(a < a)"] == some "violatedConstraint"
#guard failure ["var v = SIMD[DType.int32, 4](1)", "print(v < 5)"] == some "violatedConstraint"
#guard failure ["print(Int32(3) ** SIMD[DType.int32, 2](3, 3))"] == some "violatedConstraint"
#guard failure ["print(Int(SIMD[DType.int32, 2](1, -2)))"] == some "violatedConstraint"
#guard failure ["print(SIMD[DType.float32, 4](1).reduce_and())"] == some "violatedConstraint"
#guard failure ["print(SIMD[DType.int32, 2](1).select(1, 2))"] == some "violatedConstraint"
#guard failure
    ["var a = SIMD[DType.int32, 8](1, 2, 3, 4, 5, 6, 7, 8)",
     "print(a.slice[4, offset=6]())"] ==
  some "violatedConstraint"
#guard failure
    ["var a = SIMD[DType.int32, 8](1, 2, 3, 4, 5, 6, 7, 8)",
     "print(a.slice[4, offset=-1]())"] ==
  some "violatedConstraint"
#guard failure
    ["var a = SIMD[DType.int32, 8](1, 2, 3, 4, 5, 6, 7, 8)",
     "print(a.slice[3]())"] ==
  some "violatedConstraint"
#guard failure ["var a = SIMD[DType.int32, 2](1, 2)", "print(a.slice[4]())"] == some "violatedConstraint"
#guard failure
    ["var a = SIMD[DType.int32, 4](1, 2, 3, 4)",
     "print(a.insert[offset=3](SIMD[DType.int32, 2](50, 60)))"] ==
  some "violatedConstraint"
#guard failure ["var t = Int32(3).split()"] == some "violatedConstraint"
#guard failure ["print(SIMD[DType.int32, 4](1, 2, 3, 4).rotate_left[4]())"] == some "violatedConstraint"
#guard failure ["print(SIMD[DType.int32, 4](1, 2, 3, 4).shift_left[5]())"] == some "violatedConstraint"
#guard failure
    ["var a = SIMD[DType.int32, 4](1, 2, 3, 4)",
     "print(a.shuffle[3, 2]())"] ==
  some "violatedConstraint"
#guard failure
    ["var a = SIMD[DType.int32, 4](1, 2, 3, 4)",
     "print(a.shuffle[3, 2, 1, -1]())"] ==
  some "violatedConstraint"
#guard failure ["print(SIMD[DType.float32, 6]())"] == some "violatedConstraint"
#guard failure ["var b = True", "var v: SIMD[DType.bool, 2] = b", "print(v)"] == some "violatedConstraint"
#guard failure
    ["var b = True",
     "var a = SIMD[DType.bool, 2](True, False)",
     "print(a & b)"] ==
  some "violatedConstraint"

/-! # Which error is first -/
#guard failure
    ["var v = SIMD[DType.int32, 2](1, 2)",
     "print(v < v)",
     "var n: Int = \"a\""] ==
  some "typeMismatch"
#guard failure
    ["var v = SIMD[DType.int32, 2](1, 2)",
     "var n: Int = \"a\"",
     "print(v < v)"] ==
  some "typeMismatch"
#guard failure ["var v = SIMD[DType.int32, 3](\"a\")"] == some "noMatchingInit"
#guard failure
    ["var v = SIMD[DType.int32, 2](1, 2)",
     "var c = v[0] > 5",
     "if c:",
     "    print(v < v)",
     "print(\"ok\")"] ==
  some "violatedConstraint"

end MojoGrimoireTest.Parse.VectorErrors
