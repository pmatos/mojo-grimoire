import MojoGrimoire.Driver.Main
import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of `bitcast` and `pack_bits` (#1813). Each expected outcome is
the compiler's (the pinned nightly), as `tests/sweep/simd/` records it. A
constraint whose message has no class yet is a violated one here.
-/

namespace MojoGrimoireTest.Parse.VectorBits

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- The outcome of a `main` whose body is `body`. -/
private def outcome (body : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate ("from std.memory import bitcast, pack_bits" :: "def main():" :: body.map ("    " ++ ·))) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- What a `main` whose body is `body` prints when it finishes. -/
private def printed (body : List String) : Option (List String) :=
  match outcome body with
  | some (.finished ls) => some ls
  | _ => none

/-- The class of the error of a `main` whose body is `body`. -/
private def failure (body : List String) : Option String :=
  match outcome body with
  | some (.rejected r) => some (CheckError.className r.error)
  | _ => none

/-! # Masks -/
#guard printed
    ["var m = SIMD[DType.bool, 8](True, False, True, True, False, False, False, True)",
     "print(pack_bits[DType.uint8](m))"] ==
  some ["141"]
#guard printed
    ["var m = SIMD[DType.bool, 8](True, False, True, True, False, False, False, True)",
     "print(pack_bits(m))"] ==
  some ["141"]
#guard printed
    ["var m = SIMD[DType.bool, 16](fill=True)",
     "var x: UInt16 = pack_bits[DType.uint16](m)",
     "print(x)",
     "print(repr(x))"] ==
  some ["65535", "UInt16(65535)"]
#guard printed
    ["var m = SIMD[DType.bool, 16](True, False, True, True, False, False, False, True, False, False, False, False, True, True, False, False)",
     "print(pack_bits[DType.uint8, 2](m))"] ==
  some ["[141, 48]"]
#guard printed
    ["var m = SIMD[DType.bool, 32](fill=True)",
     "print(pack_bits[dtype=DType.uint8, width=4](m))"] ==
  some ["[255, 255, 255, 255]"]
#guard printed
    ["var m = SIMD[DType.bool, 32](fill=True)",
     "m[3] = False",
     "print(repr(pack_bits(m)))"] ==
  some ["UInt32(4294967287)"]
#guard printed
    ["var m = SIMD[DType.bool, 128](fill=False)",
     "m[1] = True",
     "print(repr(pack_bits(m)))"] ==
  some ["UInt128(2)"]
#guard printed
    ["var ctrl = SIMD[DType.uint8, 16](128)",
     "ctrl[3] = 7",
     "var m = pack_bits[DType.uint16](ctrl.eq(SIMD[DType.uint8, 16](7)))",
     "print(m, m == 8, m & 8)"] ==
  some ["8 True 8"]
#guard printed ["print(pack_bits[DType.uint8](val=SIMD[DType.bool, 8](fill=True)))"] == some ["255"]

/-! # Bits -/
#guard printed ["print(bitcast[DType.uint32, 1](SIMD[DType.uint8, 4](1, 2, 3, 4)))"] == some ["67305985"]
#guard printed ["print(bitcast[DType.uint8, 4](UInt32(67305985)))"] == some ["[1, 2, 3, 4]"]
#guard printed ["print(bitcast[DType.uint32](Float32(1.0)))"] == some ["1065353216"]
#guard printed ["print(bitcast[DType.int32](SIMD[DType.uint32, 2](1, 4294967295)))"] == some ["[1, -1]"]
#guard printed
    ["print(bitcast[DType.float32, 2](SIMD[DType.uint32, 2](1065353216, 3221225472)))"] ==
  some ["[1.0, -2.0]"]
#guard printed ["print(bitcast[DType.float64](UInt64(13835621140290830336)))"] == some ["-2.2500599765771767"]
#guard printed ["var i = -1", "print(bitcast[DType.uint64](i))"] == some ["18446744073709551615"]
#guard printed ["print(bitcast[DType.int8, 8](Int64(-2)))"] == some ["[-2, -1, -1, -1, -1, -1, -1, -1]"]
#guard printed ["print(bitcast[DType.uint16](Float16(1.5)))"] == some ["15872"]
#guard printed
    ["print(bitcast[DType.uint16, 4](SIMD[DType.float32, 2](1.0, -2.0)))"] ==
  some ["[0, 16256, 0, 49152]"]
#guard printed ["print(bitcast[DType.uint64, 2](UInt128(1)))"] == some ["[1, 0]"]
#guard printed
    ["print(bitcast[DType.uint128, 1](SIMD[DType.uint64, 2](1, 2)))"] ==
  some ["36893488147419103233"]
#guard printed
    ["var x = bitcast[DType.float32](UInt32(2143289344))",
     "print(x)",
     "print(bitcast[DType.uint32](x))"] ==
  some ["nan", "2143289344"]
#guard printed ["print(bitcast[DType.uint64](5))"] == some ["5"]
#guard printed ["print(bitcast[DType.float8_e4m3fn](UInt8(1)))"] == some ["0.001953125"]
#guard printed ["print(bitcast[DType.uint16](BFloat16(1.0)))"] == some ["16256"]
#guard printed
    ["var v = SIMD[DType.uint8, 8](1, 0, 0, 0, 0, 0, 0, 128)",
     "print(bitcast[DType.int64, 1](v), bitcast[DType.int32, 2](v), bitcast[DType.int16, 4](v))"] ==
  some ["-9223372036854775807 [1, -2147483648] [1, 0, 0, -32768]"]

/-! # Errors -/
#guard failure ["var m = SIMD[DType.uint8, 8](1)", "print(pack_bits[DType.uint8](m))"] == some "typeMismatch"
#guard failure ["print(bitcast(Float32(1.0)))"] == some "arityMismatch"
#guard failure ["print(bitcast[DType.uint32](\"a\"))"] == some "typeMismatch"
#guard failure ["print(bitcast[DType.uint8](True))"] == some "typeMismatch"
#guard failure ["print(bitcast[DType.uint8](UInt8(1), UInt8(2)))"] == some "arityMismatch"
#guard failure ["print(pack_bits[DType.uint8](SIMD[DType.bool, 8](fill=True), 1))"] == some "arityMismatch"
#guard failure
    ["var m = SIMD[DType.bool, 8](fill=True)",
     "print(pack_bits[DType.int8](m))"] ==
  some "violatedConstraint"
#guard failure
    ["var m = SIMD[DType.bool, 8](fill=True)",
     "print(pack_bits[DType.uint16](m))"] ==
  some "violatedConstraint"
#guard failure
    ["var m = SIMD[DType.bool, 16](fill=True)",
     "print(pack_bits[DType.uint8](m))"] ==
  some "violatedConstraint"
#guard failure
    ["var m = SIMD[DType.bool, 16](fill=True)",
     "print(pack_bits[DType.float16](m))"] ==
  some "violatedConstraint"
#guard failure
    ["var m = SIMD[DType.bool, 1](True)",
     "print(pack_bits[DType.bool](m))"] ==
  some "violatedConstraint"
#guard failure
    ["var m = SIMD[DType.bool, 4](fill=True)",
     "print(pack_bits[DType.bool, 4](m))"] ==
  some "violatedConstraint"
#guard failure ["print(bitcast[DType.uint32](SIMD[DType.uint8, 4](1, 2, 3, 4)))"] == some "violatedConstraint"
#guard failure ["print(bitcast[DType.bool, 1](UInt8(1)))"] == some "violatedConstraint"
#guard failure ["print(bitcast[DType.uint8](SIMD[DType.bool, 2](True, False)))"] == some "violatedConstraint"
#guard failure ["print(bitcast[DType.uint32](1.0))"] == some "violatedConstraint"
#guard failure ["print(bitcast[DType.uint16, 4](UInt32(1)))"] == some "violatedConstraint"
#guard failure ["print(bitcast[DType.uint8, 3](UInt32(1)))"] == some "violatedConstraint"

/-! Only a program that imports `bitcast` has it. -/

#guard (match parseSubset "def main():\n    print(bitcast[DType.uint32](Float32(1.0)))\n" with
  | .ok prog => (checkProgram prog).toOption.isNone
  | .error _ => false)

end MojoGrimoireTest.Parse.VectorBits
