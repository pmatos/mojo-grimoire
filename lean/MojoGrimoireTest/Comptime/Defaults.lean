import MojoGrimoire.Driver.Main

/-!
Tests of the default values of parameters (#1689): which values they give, when
they are made, and whose they are in a call through a type parameter. The rule
is checked by the probes of `tests/sweep/defaults/`; this is one test of each
part of it. Each verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.Defaults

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

private def rejected (source error : String) : Bool :=
  match result source with
  | .error e => e.1 == error
  | .ok _ => false

/-- A struct whose values show when they are made and destroyed. An `Int`
converts to it. -/
private def struct : String := "struct S(ImplicitlyCopyable):
    var n: Int
    @implicit
    def __init__(out self, n: Int):
        print(\"new\", n)
        self.n = n
    def __init__(out self, *, copy: Self):
        self.n = copy.n
    def __deinit__(deinit self):
        print(\"del\", self.n)
"

-- A value is computed once, when the program is compiled: its initializer
-- prints nothing. Each call has its own value, which dies after the call.
#guard prints (struct ++ "def f(a: S = S(3), *, b: String = \"x\" + \"y\"):
    print(a.n, b)
def main():
    f()
    f(b=\"z\")
")
  ["3 xy", "del 3", "3 z", "del 3"]

-- A default value is made after the conversion of an argument, and dies first.
#guard prints (struct ++ "def f(a: S = S(3), b: S = S(4)):
    print(a.n, b.n)
def main():
    f(b=1)
")
  ["new 1", "3 1", "del 3", "del 1"]

-- The constants among the arguments are made with them, in the order of the
-- parameters.
#guard prints (struct ++ "comptime N = S(7)
def f(a: S = S(3), b: S = S(4), c: S = S(5)):
    print(a.n, b.n, c.n)
def main():
    f(c=2, b=N)
")
  ["new 2", "3 7 2", "del 7", "del 3", "del 2"]

-- The initializer that makes constants leaves the others their default values.
#guard prints "struct P(ImplicitlyCopyable):
    var n: Int
    var k: Int
    def __init__(out self, n: Int, k: Int = 9):
        self.n = n
        self.k = k
def f(a: P = P(3)):
    print(a.n, a.k, P(1).k)
def main():
    f()
"
  ["3 9 9"]

-- A call through a type parameter takes the trait's value, and a call on the
-- struct the struct's.
#guard prints "trait Tr:
    def f(self, a: Int = 1 + 1) -> Int:
        ...
struct A(Tr):
    def __init__(out self):
        pass
    def f(self, b: Int = 5) -> Int:
        return b
def g[X: Tr](x: X) -> Int:
    return x.f()
def main():
    print(g(A()), A().f())
"
  ["2 5"]

-- A value that only the struct gives is of no use through a type parameter.
#guard rejected "trait Tr:
    def f(self, a: Int) -> Int:
        ...
struct A(Tr):
    def __init__(out self):
        pass
    def f(self, a: Int = 5) -> Int:
        return a
def g[X: Tr](x: X) -> Int:
    return x.f()
def main():
    print(g(A()))
"
  "arityMismatch"

-- A default value tells what a type parameter is, unless an argument does.
#guard prints "def f[X: Writable & Copyable](a: X = 5):
    print(a)
def main():
    f()
    f(\"a\")
"
  ["5", "a"]

-- Errors of a default value are the declaration's, called or not.
#guard rejected "def f(a: Int, b: Int = a):
    pass
def main():
    pass
"
  "valueAsType"
#guard rejected "def g() raises -> Int:
    return 1
def f(a: Int = g()):
    pass
def main():
    pass
"
  "raisingCall"
#guard rejected "def f(a: Int = f()) -> Int:
    return a
def main():
    pass
"
  "recursiveStruct"

end MojoGrimoireTest.Comptime.Defaults
