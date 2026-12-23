import MojoGrimoire.Driver.Main

/-!
Tests of the questions about the build (#1947): the answers for a plain x86-64
processor, and calls that run instructions of the machine, which stop a
program only when it reaches them. The rule is checked by the probes of
`tests/sweep/build-questions/`; this is one test of each part of it. Each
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

end MojoGrimoireTest.Comptime.Build
