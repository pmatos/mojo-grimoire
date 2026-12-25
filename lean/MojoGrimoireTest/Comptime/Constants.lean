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

/-- The program whose functions, structs and constants are `ls`. -/
private def declares (ls : List String) : String := "\n".intercalate (ls ++ ["def main():", "    pass", ""])

-- A constant is checked where it is first used, before what follows there.
#guard rejected (declares ["def f():", "    var a: Bool = N", "    yy()", "comptime N = zz"])
  "unknownVariable" "N"
#guard rejected (declares ["def f():", "    zz()", "    _ = N", "comptime N: Bool = 1"])
  "unknownVariable" "f"
-- The value of a constant is checked before the constant.
#guard rejected (declares ["comptime A: Bool = B", "comptime B: Int = True"]) "typeMismatch" "B"
-- One that needs its own value is a cycle, though a use of it is discarded.
#guard rejected (declares ["def f():", "    _ = N", "comptime N = N", "def g(a: Nope):", "    pass"])
  "recursiveStruct" "N"
-- A signature needs the constants in its types.
#guard rejected (declares ["def f():", "    g(zz)", "def g(a: Array[Int, N]):", "    pass", "comptime N = yy"])
  "unknownVariable" "N"
-- An unused constant of a function comes after all bodies of functions.
#guard rejected (declares ["def f():", "    comptime L: Bool = 1", "def g():", "    zz()"])
  "unknownVariable" "g"
-- One of a struct has its turn among the members.
#guard rejected (declares ["struct S:", "    def m(self):", "        pass", "    comptime N: Bool = 1",
    "    def n(self):", "        zz()"]) "typeMismatch" "S"
-- Names declared twice come before everything else.
#guard rejected (declares ["def f():", "    zz()", "comptime N = 1", "comptime N = 2"]) "duplicate" "N"
-- A trait that inherits from itself is a cycle.
#guard rejected (declares ["comptime N = 1", "trait Q(P):", "    pass", "trait P(Q):", "    pass"])
  "recursiveStruct" "Q"
-- In a struct and in a trait too, where what they hold is needed, and before
-- the value (`twice_after_fn_cc`, `twice_trait_e`, `twice_before_fn_cc`). What a
-- trait declares twice is found in the struct that has the trait.
#guard rejected (declares ["struct S:", "    comptime x = yy", "    var x: Int", "def f():", "    zz()"])
  "duplicate" "S"
#guard rejected (declares ["struct S(T):", "    pass", "def f():", "    zz()", "trait T:", "    comptime x: Int",
    "    comptime x: Int"]) "duplicate" "S"
#guard rejected (declares ["def f():", "    zz()", "struct S:", "    comptime x = 1", "    comptime x = 2"])
  "unknownVariable" "f"
-- A constant cannot repeat a parameter in the outermost block, and a repeated
-- variable has its value looked at first (`twice_body_*`).
#guard rejected (declares ["def f(b: Int):", "    comptime b = zz"]) "duplicate" "f"
#guard rejected (declares ["def f():", "    comptime b = 1", "    var b = zz"]) "unknownVariable" "f"
#guard rejected (declares ["def f():", "    zz()", "comptime std = 1"]) "duplicate" "std"
-- A constant is called like any value (`call_const_*`).
#guard rejected (declares ["comptime N = 1", "def f():", "    _ = N(2)"]) "missingMethod" "f"
#guard rejected (declares ["comptime N = 1", "def f():", "    _ = N(zz)"]) "unknownVariable" "f"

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

-- A constant of a block may have parameters, and sees the names around it.
#guard prints "def f[k: Int]():
    comptime M[a: Int]: Int where a > 0 = a * k
    print(M[2])
def main():
    f[5]()
"
  ["10"]
#guard rejected "def main():
    comptime M[a: Int] = a
    print(M)
"
  "notPrintable" "main"

-- Patterns of constants, and a value that does not fit one.
#guard prints "comptime (a, (b, _)) = (1, (2, 3))
def main():
    comptime _ = 4
    comptime c, d = 5, 6
    print(a, b, c, d)
"
  ["1 2 5 6"]
#guard rejected "def main():
    comptime (a, b) = (1, 2, 3)
"
  "typeMismatch" "main"

-- A left shift by any count has a value.
#guard prints "def f(n: Int) -> Int:
    return 1 << n
def main():
    comptime A: Int = 1
    comptime B = A << 64
    print(B, 1 << -1)
"
  ["0 0"]
#guard rejected "def main():
    comptime A: Int = 1
    comptime B = A >> 64
    print(B)
"
  "failedEvaluation" "main"

-- A constant declared with a type is a key, and a literal is none.
#guard prints "comptime C: Int = 9
def main():
    print({C: i for i in range(3)})
"
  ["{9: 2}"]

-- A vector, a static tuple and a variant are values of constants, of
-- parameters and of the parts of other constants.
#guard prints "from std.utils import StaticTuple, Variant
def first[v: SIMD[DType.int32, 2]]() -> Int:
    return Int(v[0])
struct S:
    comptime K = SIMD[DType.float32, 4](1, 2, 0.5, 4)
comptime T = StaticTuple[Int, 2](4, 5)
comptime V = Variant[Int, Bool](3)
comptime P = (SIMD[DType.int32, 2](1, 2), 4)
def main():
    print(first[SIMD[DType.int32, 2](7, 8)](), S.K, S.K[2])
    var t = T
    var v = V
    var p = P
    print(t[1], v[Int], p[0], p[1])
"
  ["7 [1.0, 2.0, 0.5, 4.0] 0.5", "5 3 [1, 2] 4"]

-- A text that is known at compile time keeps its type where a method, a field
-- and a parameter pass it on.
#guard prints "def size(what: StaticString) -> Int:
    return what.byte_length()
struct P[d: StaticString]:
    var name: StaticString
    def __init__(out self, name: StaticString):
        self.name = name
    def sum(self, what: StaticString) -> Int:
        return size(what) + size(self.name) * 10 + size(Self.d) * 100
def main():
    print(P[\"abc\"](\"de\").sum(\"f\"))
"
  ["321"]

end MojoGrimoireTest.Comptime.Constants
