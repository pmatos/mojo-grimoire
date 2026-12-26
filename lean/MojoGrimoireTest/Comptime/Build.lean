import MojoGrimoire.Driver.Main

/-!
Tests of the questions about the build (#1947): the answers for a plain x86-64
processor, the instructions that the model has, and calls of others, which stop
a program only when it reaches them. The rule is checked by the probes of
`tests/sweep/build-questions/` and `tests/sweep/instructions/`; this is one test of each part of it. Each
verdict but those outside the subset is the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.Build

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints, or the class of its error. -/
private def result (source : String) : Except String (List String) :=
  match parseSubset source with
  | .error (.rejected r) => .error (CheckError.className r.error)
  | .error (.syntax e) => .error e.message
  | .error (.outside o) => .error o.message
  | .ok prog => match run prog 100000 with
    | .rejected r => .error (CheckError.className r.error)
    | .finished out => .ok out
    | _ => .error "stopped"

private def prints (source : String) (out : List String) : Bool := (result source).toOption == some out

private def fails (source error : String) : Bool :=
  match result source with
  | .error e => e == error
  | .ok _ => false

#guard prints "from std.sys import CompilationTarget, is_defined
def main():
    comptime if CompilationTarget.has_avx2():
        print(\"wide\")
    else:
        print(\"portable\")
    print(CompilationTarget.is_linux(), CompilationTarget._has_feature[\"sse2\"](), is_defined[\"A\"]())
" ["portable", "True True False"]

-- The answer is no known one, so `x` may have no value.
#guard fails "from std.sys import CompilationTarget
def main():
    var x: Int
    comptime if CompilationTarget.is_linux():
        x = 1
    print(x)
" "uninitializedUse"

/-- A program that has an instruction of its own for the system `os`. -/
private def withInstruction (os : String) : String := "from std.sys import CompilationTarget, inlined_assembly
def twice(a: Int) -> Int:
    comptime if CompilationTarget." ++ os ++ "():
        return inlined_assembly[\"no such thing\", Int, constraints=\"=r,r\"](a)
    else:
        return a + a
def main():
    print(twice(4))
"

#guard prints (withInstruction "is_macos") ["8"]
#guard fails (withInstruction "is_linux") "a call of `inlined_assembly` that is reached"

-- What the processor is, and how much fits in one of its registers.
#guard prints "from std.sys import simd_width_of, simd_byte_width, bit_width_of
from std.sys.info import is_64bit
comptime W = simd_width_of[DType.float64]()
def main():
    print(SIMD[DType.float64, W](1.5), simd_width_of[Int32](), simd_width_of[DType.uint256]())
    print(simd_byte_width(), bit_width_of[Bool](), is_64bit())
" ["[1.5, 1.5] 4 0", "16 8 True"]
#guard fails "from std.sys import simd_width_of
def main():
    print(simd_width_of[String]())
" "noMatchingInit"

/-- A program that adds with a carry, and does `use` with the result `r`. -/
private def withCarry (use : String) : String := "from std.sys import llvm_intrinsic
from std.sys.intrinsics import _RegisterPackType
def add(c: UInt8, x: UInt64, y: UInt64) -> UInt64:
    var r = llvm_intrinsic[\"llvm.x86.addcarry.64\", _RegisterPackType[UInt8, UInt64]](c, x, y)
    " ++ use ++ "
    return r[1]
"

-- Any carry but 0 counts as 1.
#guard prints (withCarry "print(r[0])" ++ "def main():
    print(add(2, ~UInt64(0), 4))
") ["1", "4"]
#guard fails (withCarry "r[1] = 5" ++ "def main():
    print(add(2, 3, 4))
") "immutablePlace"
#guard fails (withCarry "pass" ++ "comptime N = add(2, 3, 4)
def main():
    print(N)
") "failedEvaluation"

/-- A program that prints what the instruction `name` gives for `args`, as an
`R`. -/
private def instruction (name R args : String) : String := s!"from std.sys import llvm_intrinsic
def main():
    print(llvm_intrinsic[\"{name}\", {R}]({args}))
"

-- An instruction sees no signs, and works lane by lane.
#guard prints (instruction "llvm.ctpop.i64" "Int" "UInt64(7)") ["3"]
#guard prints (instruction "llvm.sadd.sat" "SIMD[DType.uint8, 2]"
  "SIMD[DType.int8, 2](100, -100), SIMD[DType.uint8, 2](100, 5)") ["[127, 161]"]
#guard prints (instruction "llvm.vector.reduce.smin" "Int8" "SIMD[DType.uint8, 2](1, 200)") ["-56"]
#guard prints (instruction "llvm.x86.sse.movmsk.ps" "Int32" "SIMD[DType.float32, 4](-1, 1, -0.0, 2)") ["5"]
-- The widths do not fit, or the model lacks the instruction.
#guard fails (instruction "llvm.uadd.sat" "UInt8" "UInt8(1), UInt16(1)") "a call of `llvm_intrinsic` that is reached"
#guard prints (instruction "llvm.sqrt" "Float64" "Float64(4)") ["2.0"]
#guard prints (instruction "llvm.roundeven" "Float64" "Float64(2.5)") ["2.0"]
#guard fails (instruction "llvm.sin" "Float64" "Float64(4)") "a call of `llvm_intrinsic` that is reached"

-- A program that declares the name itself has its own function.
#guard prints "def inlined_assembly[n: Int]() -> Int:
    return n
def main():
    print(inlined_assembly[3]())
" ["3"]

-- The arguments of each call are counted, those with a name left out.
#guard callCounts "f" ((lex "f[1](a, (b, c), [d, e]) + f[2]() + f[3](a, k=b,) + f(1)\n").toOption.getD []) == [3, 0, 1]
#guard callCounts "g" ((lex "f[1](a)\n").toOption.getD []) == [0]

-- A program that imports a question is printed with its import.
#guard ((parseRaw "from std.sys import is_defined\ndef main():\n    print(is_defined[\"A\"]())\n").toOption.map (·.print)) ==
  some "from std.sys import is_defined\n\ndef main():\n    print(is_defined[\"A\"]())\n"
#guard ((parseRaw "from std.sys.info import is_64bit\nfrom std.sys import is_gpu\ndef main():\n    print(is_64bit(), is_gpu())\n").toOption.map
  (·.print)) == some "from std.sys import is_gpu\n\nfrom std.sys.info import is_64bit\n\ndef main():\n    print(is_64bit(), is_gpu())\n"

end MojoGrimoireTest.Comptime.Build
