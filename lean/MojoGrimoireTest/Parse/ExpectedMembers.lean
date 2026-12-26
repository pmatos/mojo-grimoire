import MojoGrimoire.Driver.Main
import MojoGrimoireTest.SourceLines

/-!
Tests of `.name` for a member of the type that is expected (#1819): which members it
names, what expects a type, conditionals, operators and overloaded functions, and the
errors. The results are the compiler's (the pinned nightly), recorded for programs of
the same form in `tests/sweep/expected-names`.
-/

namespace MojoGrimoireTest.Parse.ExpectedMembers

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check MojoGrimoire.Driver
open MojoGrimoireTest.SourceLines

/-- The struct `L` with two constants, a static method and an operator, and functions on it. -/
private def struct_ : List String :=
  ["@fieldwise_init", "struct L(TrivialRegisterPassable, Equatable, Writable):", "    var v: Int",
    "    comptime a = Self(0)", "    comptime b = Self(1)",
    "    @staticmethod", "    def m(n: Int) -> L:", "        return L(n)",
    "    def next(self) -> L:", "        return L(self.v + 1)",
    "    def __add__(self, o: L) -> L:", "        return L(self.v + o.v)",
    "def g(l: L) -> Int:", "    return l.v",
    "def t() -> Bool:", "    return True"]

/-- What the statements `ls` of `main` print, after `L` and the declarations `before`. -/
private def prints (ls : List String) (out : List String) (before : List String := []) : Bool :=
  runLines (struct_ ++ before ++ inMain ls) == some (.finished out)

/-- Whether the statements `ls` of `main`, after `L` and the declarations `before`, have an
error of the class `c`. -/
private def rejects (ls : List String) (c : String) (before : List String := []) : Bool :=
  match readLines (struct_ ++ before ++ inMain ls) with
  | .error (.rejected r) => CheckError.className r.error == c
  | .error _ => false
  | .ok prog => match checkProgram prog with
    | .error r => CheckError.className r.error == c
    | .ok _ => false

-- A constant, a static method, a method with its receiver, an initializer, a bound.
#guard prints ["var x: L = .b", "print(x.v)"] ["1"]
#guard prints ["var x: L = .m(4)", "print(x.v)"] ["4"]
#guard prints ["var x: L = .next(L.b)", "print(x.v)"] ["2"]
#guard prints ["var x: L = .__init__(4)", "print(x.v)"] ["4"]
#guard prints ["var x: Int8 = .MAX", "x = .MIN", "print(x)"] ["-128"]

-- The error is that of the member named after its type.
#guard rejects ["var x: L = .zz"] "unknownAttribute"
#guard rejects ["var x: L = .zz()"] "unknownAttribute"
#guard rejects ["var x: L = .v"] "unknownVariable"
#guard rejects ["var x: L = .a()"] "missingMethod"
#guard rejects ["var x: Optional[Int] = .foo"] "unknownAttribute"
#guard rejects ["var x: List[Int] = .foo"] "unknownAttribute"
#guard rejects ["var x: L = .a.v"] "typeMismatch"
#guard rejects ["var x = .a"] "caseWithoutType"
#guard rejects ["if .a:", "    pass"] "caseWithoutType"

-- What expects a type: arguments, elements, brackets, constants, defaults, results.
#guard prints ["print(g(.b))"] ["1"]
#guard prints ["var xs: List[L] = [.a, .b]", "xs.append(.b.next())", "print(xs[1].v, xs[2].v)"] ["1 2"]
#guard prints ["var x: Tuple[L, Int] = (.b, 3)", "print(x[0].v)"] ["1"]
#guard prints ["print(h[.b](), h[.b.next()](), h())"] ["1 2 0"] ["def h[l: L = .a]() -> Int:", "    return l.v"]
#guard prints ["print(C.v)"] ["2"] ["comptime C: L = .a.next().next()"]
#guard prints ["print(k(), k(.a), k(l=.b))"] ["1 0 1"] ["def k(l: L = .b) -> Int:", "    return l.v"]
#guard prints ["print(r().v)"] ["1"] ["def r() -> L:", "    return .b"]
#guard prints ["print(n(), n[.MIN]())"] ["127 -128"] ["def n[x: Int8 = .MAX]() -> Int8:", "    return x"]

-- In a chain the type is that of its start.
#guard prints ["var x: L = .a.next().next()", "print(x.v)"] ["2"]
#guard prints ["var x: L = (.a).next()", "print(x.v)"] ["1"]
#guard rejects ["var x: Int = .a.next().v"] "unknownAttribute"

-- Conditionals.
#guard prints ["var x: L = .b if t() else .a", "print(x.v)"] ["1"]
#guard prints ["var x = .b if t() else L.a", "print(x.v)"] ["1"]
#guard prints ["print(g(L.a if t() else .b))"] ["0"]
#guard rejects ["var x = .a if t() else .b"] "caseWithoutType"
#guard rejects ["var x = .a if t() else 3"] "unknownAttribute"
#guard rejects ["var x: L = .a if t() else 3"] "typeMismatch"
#guard rejects ["var x: L = .a if t() else .zz"] "unknownAttribute"
#guard rejects ["h[.a if True else .b]()"] "caseWithoutType" ["def h[l: L]():", "    pass"]
#guard prints ["h[.a if True else L.b]()"] ["0"] ["def h[l: L]():", "    print(l.v)"]

-- Operators, comparisons in a chain, and operators in place.
#guard prints ["var x = L.a + .b", "print(x.v, x == .b, .a == x)"] ["1 True False"]
#guard rejects ["var x: L = .a + L.b"] "caseWithoutType"
#guard rejects ["print(.a == .b)"] "caseWithoutType"
#guard prints ["var y: UInt8 = 3", "print(.MAX - y, y < .MAX)"] ["252 True"]
#guard prints ["var x = 3", "print(1 < x < .MAX, .MIN < x < .MAX)"] ["True True"]
-- The second operand of a chain has no type, and a later one has a type in each comparison.
#guard rejects ["var x = 1", "print(x < .MAX < 2)"] "caseWithoutType"
#guard rejects ["var x = 1", "print(1 < x < .MAX < .MAX)"] "caseWithoutType"
#guard prints ["var x = 1", "print(0 < x < .MAX < 5)"] ["False"]
#guard prints ["var x: Int8 = -100", "x += .MAX", "print(x)"] ["27"]
#guard rejects ["var x: L = .b", "x += .a"] "missingMethod"
#guard rejects ["var s: String = \"a\"", "var y: String = .foo + s"] "caseWithoutType"

-- Overloaded functions take it for any parameter, and `print` for none.
private def two : List String :=
  ["def f(l: L, n: Int):", "    print(l.v, n)", "def f(n: Int, s: String):", "    print(n, s)",
    "def f(l: L):", "    print(l.v)", "def f(n: Int):", "    print(n)"]
#guard prints ["f(.b, 3)"] ["1 3"] two
#guard prints ["f(.MAX, String(\"a\"))"] ["9223372036854775807 a"] two
#guard rejects ["f(.a)"] "ambiguousCall" two
#guard rejects ["print(.a)"] "typeMismatch"
#guard prints ["p(L.a, .b)", "p(.b, L.a)"] ["L(v=1)", "L(v=0)"]
  ["def p[T: Copyable & Writable](x: T, y: T):", "    print(y)"]

-- `min` and `max` take the type of the other argument.
#guard prints ["var x = 5", "x = min(x, .MAX)", "print(x, max(3, .MIN), min(.MAX, 3))"] ["5 3 3"]

-- Named arguments, parameters in brackets, and methods that every type has.
#guard prints ["var x: L = .m(n=3)", "print(x.v, g(.m(n=4)))"] ["3 4"]
#guard prints ["var xs: List[L] = [.m(n=3), .b]", "xs[1] = .copy(L.a)", "print(xs[0].v, xs[1].v)"] ["3 0"]
#guard prints ["var x: Int = .__init__(3)", "print(x, g(.m(.MIN.__add__(1).__abs__())))"] ["3 9223372036854775807"]
#guard rejects ["var x: L = .m(1, z=3)"] "unexpectedKeyword"
#guard rejects ["var x: L = .m[3](1)"] "arityMismatch"
private def sized : List String :=
  ["struct K(Copyable):", "    var v: Int", "    def __init__(out self, v: Int):", "        self.v = v",
    "    @staticmethod", "    def p[k: Int](n: Int = 0) -> K:", "        return K(k + n)"]
#guard prints ["var x: K = .p[4]()", "x = .p[k=5](n=2)", "print(x.v)"] ["7"] sized
#guard rejects ["var x: K = .p()"] "arityMismatch" sized

-- What gives an element no type, and what a value without a place cannot do.
#guard rejects ["var xs: List[L] = [.a for _ in range(2)]"] "caseWithoutType"
#guard rejects ["for x in [.a, L.b]:", "    print(x.v)"] "caseWithoutType"
#guard rejects ["var x, y = L.a, .b"] "noMatchingInit"
#guard rejects ["var x: L = .a^"] "transferFromElement"
#guard rejects ["ref x: L = .a"] "escapingReference"

-- A type parameter that only such members would tell has no value.
private def generic : List String :=
  ["def p[T: Copyable](x: T, y: T):", "    print(1)", "def q[T: Copyable](x: T, n: Int):", "    print(n)",
    "def q[T: Copyable](x: T, n: L):", "    print(n.v)"]
#guard rejects ["p(.a, .b)"] "arityMismatch" generic
#guard rejects ["q(.a, 3)"] "noMatchingInit" generic
#guard rejects ["q(L.a, .b)"] "ambiguousCall" generic
#guard rejects ["print(min(.MAX, .MIN))"] "noMatchingInit"

end MojoGrimoireTest.Parse.ExpectedMembers
