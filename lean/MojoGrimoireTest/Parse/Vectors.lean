import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the values of vectors (#1813). Each expected outcome is
the compiler's (the pinned nightly), as `tests/sweep/simd/` records it.
-/

namespace MojoGrimoireTest.Parse.Vectors

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The outcome of a `main` whose body is `body`. -/
private def outcome (body : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate ("def main():" :: body.map ("    " ++ ·))) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- What a `main` whose body is `body` prints when it finishes. -/
private def printed (body : List String) : Option (List String) :=
  match outcome body with
  | some (.finished ls) => some ls
  | _ => none

/-! # Making a vector -/
#guard printed ["print(SIMD[DType.float64, 4](1.0, 2.5, 3.0, 4.0))"] == some ["[1.0, 2.5, 3.0, 4.0]"]
#guard printed ["print(SIMD[DType.float32, 4]())"] == some ["[0.0, 0.0, 0.0, 0.0]"]
#guard printed ["print(SIMD[DType.int32, 4](7))"] == some ["[7, 7, 7, 7]"]
#guard printed ["print(SIMD[.int32, 4](1, 2, 3, 4))"] == some ["[1, 2, 3, 4]"]
#guard printed ["print(SIMD[dtype=DType.int32, length=2](1, 2))"] == some ["[1, 2]"]
#guard printed ["var x: SIMD[DType.int32, 4] = [1, 2, 3, 4]", "print(x)"] == some ["[1, 2, 3, 4]"]
#guard printed ["var x: SIMD[DType.int32, 4] = 5", "print(x)"] == some ["[5, 5, 5, 5]"]
#guard printed ["var x: SIMD[DType.float32, 4] = 5", "print(x)"] == some ["[5.0, 5.0, 5.0, 5.0]"]
#guard printed ["var s: Int32 = 9", "var x: SIMD[DType.int32, 4] = s", "print(x)"] == some ["[9, 9, 9, 9]"]
#guard printed ["var s = 9", "var x = SIMD[DType.int32, 4](s)", "print(x)"] == some ["[9, 9, 9, 9]"]
#guard printed
    ["var v = SIMD[DType.float64, 4](1, 2, 3.7, -4.9)",
     "print(SIMD[DType.int32, 4](v))"] ==
  some ["[1, 2, 3, -4]"]
#guard printed ["print(SIMD[DType.bool, 4](fill=True))"] == some ["[True, True, True, True]"]
#guard printed ["print(SIMD[DType.bool, 4](1, 0, 1, 2))"] == some ["[True, False, True, True]"]
#guard printed ["print(SIMD[DType.int8, 2](300, -129))"] == some ["[44, 127]"]
#guard printed ["print(SIMD[DType.int32, 1](5))"] == some ["5"]
#guard printed ["print(SIMD[DType.float32, 4](1, 2.5, 3, 4))"] == some ["[1.0, 2.5, 3.0, 4.0]"]
#guard printed ["var f = 2.7", "print(SIMD[DType.int32, 2](f))"] == some ["[2, 2]"]
#guard printed
    ["var b = Scalar[DType.bool](True)",
     "print(SIMD[DType.bool, 2](b), SIMD[DType.int32, 2](b))"] ==
  some ["[True, True] [1, 1]"]
#guard printed ["var v: SIMD[DType.int32, 2] = [[1], 2]", "print(v)"] == some ["[1, 2]"]
#guard printed
    ["var v = SIMD[DType.float32, 2](1, 2)",
     "v = 5",
     "print(v)",
     "v = 0.1",
     "print(v)"] ==
  some ["[5.0, 5.0]", "[0.1, 0.1]"]

/-! # Lanes -/
#guard printed
    ["var v = SIMD[DType.int32, 4](1, 2, 3, 4)",
     "print(v[0], v[3])",
     "for i in range(4):",
     "     print(v[i])"] ==
  some ["1 4", "1", "2", "3", "4"]
#guard printed
    ["var v = SIMD[DType.int32, 4](1, 2, 3, 4)",
     "v[2] = 9",
     "v[0] += 5",
     "print(v)"] ==
  some ["[6, 2, 9, 4]"]
#guard printed ["var v = SIMD[DType.int8, 4](1, 2, 3, 4)", "v[0] = 300", "print(v)"] == some ["[44, 2, 3, 4]"]
#guard printed ["var v = SIMD[DType.int32, 4](1, 2, 3, 4)", "var n: Int = v.length", "print(n)"] == some ["4"]
#guard printed
    ["var v = SIMD[DType.int32, 2](1, 2)",
     "var w = v",
     "w[0] = 9",
     "print(v, w)"] ==
  some ["[1, 2] [9, 2]"]
#guard printed
    ["var v = SIMD[DType.bool, 2](True, False)",
     "if v[0]:",
     "     print(\"y\")",
     "var b: Bool = v[0]",
     "print(b)"] ==
  some ["y", "True"]
#guard printed
    ["var v = SIMD[DType.float32, 2](3, 4)",
     "v[0] /= 2",
     "v[1] -= 0.5",
     "v[1] **= 2",
     "print(v)"] ==
  some ["[1.5, 12.25]"]
#guard printed
    ["var v = SIMD[DType.float32, 2](3, 1)",
     "var s = v[0] / 2 + v[1]",
     "print(s, v[0] * 1.5, v[0] > v[1], v[0] == 3)"] ==
  some ["2.5 4.5 True True"]
#guard printed
    ["var v = SIMD[DType.bool, 2](True, False)",
     "var x = v[0]",
     "x = True",
     "var y = True",
     "y = v[1]",
     "print(x, y)"] ==
  some ["True False"]

/-! # Operators -/
#guard printed
    ["var v = SIMD[DType.float16, 4](0.1, 1000, 65504, 3)",
     "print(v + v, v * v, v / 3, v - 1, 1 / v)"] ==
  some ["[0.19995117, 2000.0, inf, 6.0] [0.009994507, inf, inf, 9.0] [0.033325195, 333.25, 21840.0, 1.0] [-0.89990234, 999.0, 65504.0, 2.0] [10.0, 0.0010004044, 1.5258789e-05, 0.33325195]"]
#guard printed
    ["print(Int32(3) == SIMD[DType.int32, 2](3, 3), SIMD[DType.int32, 2](3, 3) == Int32(3), 3 != SIMD[DType.int32, 2](3, 3))"] ==
  some ["True True False"]
#guard printed
    ["var a = SIMD[DType.int32, 4](3)",
     "print(a == 3, 3 == a, a == 4, a != 4)"] ==
  some ["True True False True"]
#guard printed
    ["var a = SIMD[DType.int32, 2](1, 0)",
     "var b = SIMD[DType.int32, 2](0, 5)",
     "print(a and b, a or b)"] ==
  some ["[0, 5] [1, 0]"]
#guard printed
    ["var a = SIMD[DType.float32, 4](1.1, 2, -3, 0)",
     "print(a ** 3, a ** -2, a ** 0.5, a ** 2.5, a ** a)"] ==
  some ["[1.3310001, 8.0, -27.0, 0.0] [0.82644624, 0.25, 0.11111111, inf] [1.0488088, 1.4142135, nan, 0.0] [1.2690588, 5.656854, nan, 0.0] [1.1105343, 4.0, -0.037037037, 1.0]"]

/-! # Comparisons and truth -/
#guard printed ["var a = SIMD[DType.uint8, 2](200, 1)", "print(a.gt(100))"] == some ["[True, False]"]
#guard printed
    ["var a = SIMD[DType.int32, 2](1, 0)",
     "if a:",
     "    print(\"t\")",
     "else:",
     "    print(\"f\")"] ==
  some ["t"]
#guard printed
    ["var a = SIMD[DType.int32, 2](1, 0)",
     "if a.gt(0):",
     "    print(\"t\")",
     "else:",
     "    print(\"f\")"] ==
  some ["t"]
#guard printed ["print(not SIMD[DType.int32, 2](1, 0))"] == some ["False"]
#guard printed
    ["print(all(SIMD[DType.bool, 2](True, False)), any(SIMD[DType.bool, 2](True, False)), all(SIMD[DType.int32, 2](1, 2)))"] ==
  some ["False True True"]
#guard printed
    ["var v = SIMD[DType.int32, 2](3, 1)",
     "while v.gt(0).reduce_or():",
     "    v = max(v - 1, 0)",
     "    print(v)"] ==
  some ["[2, 0]", "[1, 0]", "[0, 0]"]

/-! # Reductions -/
#guard printed
    ["var a = SIMD[DType.float32, 4](3.5, -2, 7, 5)",
     "print(a.reduce_add(), a.reduce_mul(), a.reduce_max(), a.reduce_min())"] ==
  some ["13.5 -245.0 7.0 -2.0"]
#guard printed
    ["var a = SIMD[DType.int8, 4](100, 100, 100, 7)",
     "print(a.reduce_add(), a.reduce_mul())"] ==
  some ["51 -64"]
#guard printed
    ["var a = SIMD[DType.bool, 4](True, False, True, True)",
     "print(a.reduce_and(), a.reduce_or(), a.reduce_bit_count())"] ==
  some ["False True 3"]
#guard printed ["print(SIMD[DType.uint8, 4](3, 255, 0, 1).reduce_bit_count())"] == some ["11"]
#guard printed ["var a = SIMD[DType.float32, 4](1e8, 1, -1e8, 1)", "print(a.reduce_add())"] == some ["2.0"]
#guard printed
    ["var a = SIMD[DType.float32, 8](1e8, 1, -1e8, 1, 0.5, 1e8, 3, -1e8)",
     "print(a.reduce_add(), a.reduce_mul())"] ==
  some ["0.0 1.50000005e+32"]
#guard printed ["print(Int32(5).reduce_add(), Int32(5).reduce_max())"] == some ["5 5"]
#guard printed
    ["print(SIMD[DType.bool, 4](True, False, True, True).reduce_min(), SIMD[DType.bool, 4](True, True, True, True).reduce_min())"] ==
  some ["False True"]

/-! # Methods and functions -/
#guard printed
    ["var a = SIMD[DType.bool, 2](True, False)",
     "print(a.cast[DType.int32](), a.cast[DType.float32](), a.cast[DType.uint8]())"] ==
  some ["[1, 0] [1.0, 0.0] [1, 0]"]
#guard printed
    ["var s: Int32 = 300",
     "print(s.cast[DType.int8](), Int(7).cast[DType.float32]())"] ==
  some ["44 7.0"]
#guard printed
    ["var a = SIMD[DType.int32, 2](1, -2)",
     "print(SIMD[DType.uint8, 2](a), SIMD[DType.float32, 2](a), SIMD[DType.bool, 2](a))"] ==
  some ["[1, 254] [1.0, -2.0] [True, True]"]
#guard printed
    ["var m = SIMD[DType.bool, 4](True, False, True, False)",
     "print(m.select(1, 0))"] ==
  some ["[1, 0, 1, 0]"]
#guard printed
    ["var a = SIMD[DType.int32, 4](1, 2, 3, 4)",
     "print(a.insert[offset=1](Int32(9)))"] ==
  some ["[1, 9, 3, 4]"]
#guard printed
    ["var a = SIMD[DType.int32, 2](1, 2)",
     "print(a.join(a + 5), Int32(3).join(4), a.interleave(a + 5))"] ==
  some ["[1, 2, 6, 7] [3, 4] [1, 6, 2, 7]"]
#guard printed ["var t = SIMD[DType.int32, 2](1, 2).split()", "print(t)"] == some ["(1, 2)"]
#guard printed ["print(SIMD[DType.int32, 4](1, 2, 3, 4).rotate_left[-4]())"] == some ["[1, 2, 3, 4]"]
#guard printed ["print(SIMD[DType.int32, 4](1, 2, 3, 4).rotate_right[-2]())"] == some ["[3, 4, 1, 2]"]
#guard printed
    ["var a = SIMD[DType.int32, 4](1, 2, 3, 4)",
     "print(a.shuffle[3, 2, 1, 4]())"] ==
  some ["[4, 3, 2, 1]"]
#guard printed
    ["var a = SIMD[DType.int32, 4](-5, 2, 30, 4)",
     "print(a.clamp(0, 10), a.clamp(10, 0), Int32(50).clamp(0, 10))"] ==
  some ["[0, 2, 10, 4] [10, 10, 10, 10] 10"]
#guard printed
    ["var a = SIMD[DType.float32, 4](1, 2, 3, 4)",
     "print(a.fma(2, 1), a.fma(a, a), SIMD[DType.int32, 4](1, 2, 3, 4).fma(2, 1))"] ==
  some ["[3.0, 5.0, 7.0, 9.0] [2.0, 6.0, 12.0, 20.0] [3, 5, 7, 9]"]
#guard printed
    ["var v = SIMD[DType.int32, 2](1, 5)",
     "print(max(v, 3), max(v, Int32(4)), min(v, [2, 9]))"] ==
  some ["[3, 5] [4, 5] [1, 5]"]
#guard printed
    ["print(Scalar[DType.bool](True).reduce_max(), Float32(2.5).reduce_add(), Int8(3).slice[1](), Int32(5).join(Int32(6)))"] ==
  some ["True 2.5 3 [5, 6]"]
#guard printed ["print(abs(SIMD[DType.bool, 2](True, False)))"] == some ["[True, False]"]

end MojoGrimoireTest.Parse.Vectors
