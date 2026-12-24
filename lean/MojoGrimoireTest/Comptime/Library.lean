import MojoGrimoire.Driver.Main

/-!
Tests of the small names of the library (#2079): imports from any module that
has a name, the calls that stand for an expression, the place of a call, and
`global_constant`; and of the choice among functions that take different types
of texts (#1820). The rules are checked by the probes of
`tests/sweep/library-names/` and `tests/sweep/numerics/`; this is one test of
each part of them. Each verdict but those outside the subset is the pinned
compiler's.
-/

namespace MojoGrimoireTest.Comptime.Library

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
    | .outside what _ => .error what
    | _ => .error "stopped"

private def prints (source : String) (out : List String) : Bool := (result source).toOption == some out

private def fails (source error : String) : Bool :=
  match result source with
  | .error e => e == error
  | .ok _ => false

-- A module passes on the names that it imports.
#guard prints "from std.math.math import sqrt
from std.simd import Int
def main():
    var n: Int = 3
    print(sqrt(16.0), n)
" ["4.0 3"]

#guard prints "from std.sys.info import platform_map
from std.reflection import get_function_name, source_location
from std.utils.numerics import max_finite
comptime nowhere = source_location()
def f(): pass
def main():
    print(platform_map[\"width\", linux=4, macos=8](), get_function_name[f](), max_finite[DType.int8]())
    var here = source_location()
    print(here.line(), here.column(), nowhere.line())
" ["4 f 127", "8 31 0"]

-- An assertion is off, unless it asks to be checked.
#guard prints "def main():
    debug_assert(1 > 2, \"never\", 3)
    print(1)
" ["1"]
#guard fails "def main():
    debug_assert[assert_mode=\"safe\"](1 > 2, \"never\")
" "a `debug_assert` that fails"

/-- A program with the constant `c` of the type `t`, and the statement `s`. -/
private def withConstant (t c s : String) : String := "from std.builtin.globals import global_constant
comptime c: " ++ t ++ " = " ++ c ++ "
def main():
    " ++ s ++ "
"

#guard prints (withConstant "Array[Int, 3]" "[1, 2, 3]" "for i in range(3): print(global_constant[c]()[i])") ["1", "2", "3"]
#guard prints (withConstant "Int" "7" "print(global_constant[c](), global_constant[c * 2]())") ["7 14"]
#guard fails (withConstant "Array[Int, 3]" "[1, 2, 3]" "global_constant[c]()[0] = 4") "immutablePlace"
#guard fails (withConstant "List[Int]" "[1, 2, 3]" "print(global_constant[c]()[0])") "violatedConstraint"
#guard fails (withConstant "Int" "7" "print(global_constant())") "arityMismatch"

/-- A program with the functions `f(a)` and `f(b)`, and a call with `args`. -/
private def withTexts (a b args : String) : String := "def f(" ++ a ++ ") -> Int: return 1
def f(" ++ b ++ ") -> Int: return 2
def main():
    var v = String(\"a\")
    var k: StaticString = \"b\"
    print(f(" ++ args ++ "))
    _ = k
    _ = v
"

#guard prints (withTexts "x: StaticString" "x: StringSpan" "\"a\"") ["1"]
#guard prints (withTexts "x: StaticString" "x: StringSpan" "v") ["2"]
#guard prints (withTexts "x: String" "x: StringSpan" "k") ["2"]
#guard prints (withTexts "x: StringSpan" "x: Int" "v") ["1"]
#guard prints (withTexts "x: String, y: Int" "x: StaticString, y: Float64" "k, 1") ["2"]
#guard fails (withTexts "x: StaticString, y: Int" "x: String, y: Float64" "\"a\", 1") "ambiguousCall"
#guard fails (withTexts "x: StaticString" "x: Int" "v") "noMatchingInit"

/-- A program that has a logger with the arguments `l`, and the statement `s`. -/
private def withLogger (l s : String) : String := "from std.logger import Level, Logger
def main():
    var l = Logger" ++ l ++ "
    " ++ s ++ "
"

#guard prints (withLogger "[Level.info]()" "l.info(\"a\"); l.info(\"b\", 2, sep=\"-\"); l.debug(\"c\")") ["info::: a", "info::: b-2"]
#guard prints (withLogger "[Level.trace](prefix=\"p \")" "l.error(1, end=\"!\\n\")") ["p 1!"]
#guard prints (withLogger "()" "l.error(\"a\"); print(Level.info, Level.info < Level.error)") ["info True"]
#guard fails (withLogger "[Level.info]()" "l.critical(\"a\")") "a critical message, which ends the program"
#guard fails (withLogger "[Level.info]()" "l.loud(\"a\")") "unknownAttribute"

/-- A program that draws random numbers in the statement `s`, after `seed(1)`. -/
private def withRandom (s : String) : String := "from std.random import Random, rand, randint, randn_float64, random_float64, random_si64, random_ui64, seed, shuffle
def main():
    seed(1)
    var a = List(length=3, fill=Int(0))
    var b = List(length=2, fill=Float64(0))
    " ++ s ++ "
"

#guard prints (withRandom "print(random_ui64(1, 6), random_si64(-9, -9), random_float64(max=5))") ["5 -9 2.9286297419006795"]
#guard prints (withRandom "randint(a, 1, 6); rand(b, int_scale=2); print(a, b)") ["[5, 4, 1] [0.25, 0.0]"]
#guard prints (withRandom "for i in range(3): a[i] = i\n    shuffle(a); print(a)") ["[0, 2, 1]"]
#guard prints (withRandom "var r = Random[1](seed=77, offset=3); print(r.step())") ["[77, 0, 2, 1995660793]"]
#guard fails (withRandom "print(randn_float64())") "a normally distributed random number"

-- A struct can have a parameter whose type is declared further down.
#guard prints "struct S[v: Late]:
    var x: Int
    def __init__(out self): self.x = Self.v.n
def main():
    print(S[Late(2)]().x)
@fieldwise_init
struct Late(ImplicitlyCopyable):
    var n: Int
" ["2"]

-- A program is printed with the import of each small name.
#guard ((parseRaw "from std.builtin.globals import global_constant\ndef main():\n    print(global_constant[3]())\n").toOption.map (·.print)) ==
  some "from std.builtin.globals import global_constant\n\ndef main():\n    print(global_constant[3]())\n"

end MojoGrimoireTest.Comptime.Library
