import MojoGrimoire.Driver.Main
import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the constructions of vectors without a number of lanes or in braces,
of vectors as constants, and of what a vector lacks (#1813). Each expected
outcome is the compiler's, as `tests/sweep/vector-inits/` records it.
-/

namespace MojoGrimoireTest.Parse.VectorInits

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `src` prints, or the class of its error. -/
private def result (src : String) : Except String (List String) :=
  match parseSubset src with
  | .error (.rejected r) => .error (CheckError.className r.error)
  | .error _ => .error "not read"
  | .ok prog => match run prog 100000 with
    | .finished out => .ok out
    | .rejected r => .error (CheckError.className r.error)
    | _ => .error "not finished"

/-- `result` of a `main` whose body is `body`. -/
private def body (body : List String) : Except String (List String) :=
  result ("\n".intercalate ("def main():" :: body.map ("    " ++ ·)) ++ "\n")

/-- Whether `r` printed the lines `out`. -/
private def prints (r : Except String (List String)) (out : List String) : Bool :=
  match r with | .ok o => o == out | .error _ => false

/-- Whether `r` is an error of the class `c`. -/
private def fails (r : Except String (List String)) (c : String) : Bool :=
  match r with | .error e => e == c | .ok _ => false

/-! # `SIMD[t](x)` -/
#guard prints (body ["var v = SIMD[DType.int32, 2](1, 300)", "print(SIMD[DType.int8](v), SIMD[dtype=DType.int64](v))"])
  ["[1, 44] [1, 300]"]
#guard prints (body ["print(SIMD[DType.uint8](300), SIMD[DType.int8](1.5), SIMD[DType.float32](1.5))"]) ["44 1 1.5"]
#guard prints (body ["var v = SIMD[DType.int32, 2](1, 300)", "print(v.cast[DType.int8]())"]) ["[1, 44]"]
#guard fails (body ["print(Int8(1.5))"]) "violatedConstraint"
#guard fails (body ["print(SIMD[DType.bool](True))"]) "violatedConstraint"
#guard fails (body ["print(SIMD[DType.int8]())"]) "noMatchingInit"
#guard fails (body ["print(SIMD[DType.int8](1, 2))"]) "noMatchingInit"
#guard fails (body ["print(SIMD[DType.bool](fill=True))"]) "noMatchingInit"
#guard fails (body ["var v = SIMD[DType.int32, 2](1, 300)", "print(Scalar[DType.int8](v))"]) "violatedConstraint"
#guard fails (body ["var x: SIMD[DType.int8] = 3", "print(x)"]) "arityMismatch"
#guard prints (body ["var x: SIMD[DType.int8, _] = SIMD[DType.int8, 4](3)", "print(x)"]) ["[3, 3, 3, 3]"]

/-! # Braces -/
#guard prints (body ["var v: SIMD[DType.int32, 2] = {1, 2}", "v += {1, 2}", "print(v, v + {1, 2})"]) ["[2, 4] [3, 6]"]
#guard prints (body ["var x: Int32 = {}", "var y: Bool = {}", "var a = Int64(3)", "var z: Int32 = {a}", "print(x, y, z)"])
  ["0 False 3"]
#guard prints (body ["var xs: List[Int] = {}", "print(xs)"]) ["[]"]
#guard fails (body ["var x: Int = {1.5}", "print(x)"]) "violatedConstraint"
#guard fails (body ["var v: SIMD[DType.int32, 2] = {True, False}", "print(v)"]) "noMatchingInit"

/-! # Constants -/
#guard prints (result "comptime V = SIMD[DType.int8, 2](1, 2)


def f(v: SIMD[DType.int8, 2] = V, w: SIMD[DType.float32, 2] = 3):
    print(v, w, V + 1)


def main():
    f()
") ["[1, 2] [3.0, 3.0] [2, 3]"]

/-! # What is missing -/
#guard fails (body ["var v = SIMD[DType.int32, 2](1, 2)", "for x in v:", "    print(x)"]) "missingMethod"
#guard fails (body ["var v = SIMD[DType.int32, 2](1, 2)", "var it = iter(v)", "print(1)"]) "noMatchingInit"
#guard fails (body ["var v = SIMD[DType.int32, 2](1, 2)", "print(v[0:1])"]) "typeMismatch"
#guard fails (body ["var v = 3", "print(v[0:1])"]) "typeMismatch"
#guard fails (body ["var v = SIMD[DType.int32, 2](1, 2)", "print(v @ v)"]) "missingMethod"
#guard fails (body ["print(DType.invalid)"]) "unknownAttribute"

end MojoGrimoireTest.Parse.VectorInits
