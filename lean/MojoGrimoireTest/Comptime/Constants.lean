import MojoGrimoire.Driver.Main

/-!
Tests of compile-time constants (#1814): when one is computed, and what its
uses are in the program that runs. The rule is checked by the probes of
`tests/sweep/comptime/`; this is one test of each part of it. Each verdict is
the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.Constants

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints, or the class of its error and the
declaration that it is in. -/
private def result (source : String) : Except (String × String) (List String) :=
  let bad (r : Rejection) := .error (CheckError.className r.error, r.decl)
  match parseSubset source with
  | .error (.rejected r) => bad r
  | .error (.syntax e) => .error ("syntax", e.message)
  | .error (.outside o) => .error ("outside", o.message)
  | .ok prog => match run prog 100000 with
    | .rejected r => bad r
    | .finished out => .ok out
    | _ => .error ("stopped", "")

private def prints (source : String) (out : List String) : Bool := (result source).toOption == some out

private def rejected (source error decl : String) : Bool :=
  match result source with
  | .error e => e == (error, decl)
  | .ok _ => false

-- A constant is computed once, in the order that later constants need it.
#guard prints "def f(n: Int) -> Int:
    return n * n
comptime B = A + 1
comptime A = f(3)
def main():
    print(A, B)
"
  ["9 10"]

-- A constant of a block, two constants at once, and a value computed in place.
#guard prints "def main():
    comptime N = 2
    comptime a, b = (N + 1, N * 2)
    var x = comptime (a + b)
    print(x, a, b)
"
  ["7 3 4"]

-- A constant that no reached code uses is checked but not computed.
#guard prints "def f(n: Int) -> Int:
    return n // 0
comptime A = f(3)
def main():
    print(1)
"
  ["1"]

-- A constant list is a new value at each `materialize`; its element needs none.
#guard prints "def build() -> List[Int]:
    var xs = List[Int]()
    for i in range(4):
        xs.append(i * i)
    return xs^
comptime XS = build()
def main():
    var a = materialize[XS]()
    a.append(7)
    print(len(a), a[4], comptime (XS[3]), comptime (len(XS)))
"
  ["5 7 9 4"]

-- A use that would copy such a constant.
#guard rejected "comptime XS = [1, 2]
def main():
    var a = XS
    print(len(a))
"
  "notMaterializable" "main"

-- A constant with parameters, and a constant that is a type.
#guard prints "comptime Twice[n: Int] = n * 2
comptime T = Int
def main():
    var x: T = Twice[Twice[3]]
    print(x)
"
  ["12"]

-- A constant is made last among the arguments of a call.
#guard prints "@fieldwise_init
struct S(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, *, copy: Self):
        self.n = copy.n
        print(\"copy\", self.n)
    def __deinit__(deinit self):
        print(\"del\", self.n)
def g(n: Int) -> S:
    print(\"g\")
    return S(n)
def two(a: S, b: S):
    print(\"two\", a.n, b.n)
comptime C = S(1)
def main():
    two(C, g(2))
"
  ["g", "two 1 2", "del 1", "del 2"]

-- Code that runs at compile time has no C functions and no files around it. No
-- `try` helps, and it matters only if the run gets there.
private def around (e : String) : String := "from std.ffi import external_call
from std.os.path import exists
def size(n: Int) -> Int:
    if n > 0:
        return n
    return external_call[\"labs\", Int](n)
def safe() -> Int:
    try:
        if exists(\"a\"):
            raise Error(\"b\")
    except:
        return 1
    return 2
def given(n: Int, by: Int = size(-3)) -> Int:
    return n * by
comptime N = " ++ e ++ "
def main():
    print(N, size(-4), given(2, 5))
"
#guard prints (around "size(3)") ["3 4 10"]
#guard rejected (around "size(-3)") "failedEvaluation" "N"
#guard rejected (around "external_call[\"labs\", Int](-3)") "failedEvaluation" "N"
#guard rejected (around "safe()") "failedEvaluation" "N"
#guard rejected (around "given(2)") "failedEvaluation" "N"

-- What it prints is lost, also to the standard error output.
#guard prints "from std.sys import stderr
def f() -> Int:
    print(\"a\", file=stderr)
    return 3
comptime N = f()
def main():
    print(N)
" ["3"]

-- It may call a function through its value.
#guard prints "def base(a: Int) -> Int:
    return a * 3
def mid(a: Int) -> Int:
    var h = base
    return h(a) + 1
def ap(g: def(Int) thin -> Int) -> Int:
    return g(2)
comptime N = ap(mid)
def main():
    print(N)
" ["7"]

end MojoGrimoireTest.Comptime.Constants
