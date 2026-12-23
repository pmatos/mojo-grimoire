import MojoGrimoire.Driver.Main

/-!
Tests of parameters in brackets (#1814): values, types, inference, defaults
and claims. The rule is checked by the probes of
`tests/sweep/comptime-params/`; this is one test of each part of it. Each
verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.Parameters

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

-- One copy of the function for each set of values.
#guard prints "def f[n: Int, up: Bool = True](x: Int) -> Int:
    comptime if up:
        return x + n
    else:
        return x - n
def main():
    print(f[2](10), f[2, False](10), f[up=False, n=3](10))
"
  ["12 8 7"]

-- A parameter that the types of the arguments give.
#guard prints "@fieldwise_init
struct V[n: Int](Movable):
    var x: Int
    def size(self) -> Int:
        return Self.n * self.x
def total[m: Int, //](v: V[m]) -> Int:
    return m + v.x
def main():
    var v = V[4](5)
    print(v.size(), total(v))
"
  ["20 9"]

-- Recursion over a parameter ends by a branch on it.
#guard prints "def down[n: Int]():
    print(n)
    comptime if n > 0:
        down[n - 1]()
def main():
    down[2]()
"
  ["2", "1", "0"]

-- Equal polynomials in the parameters give one type, and others do not.
#guard prints "@fieldwise_init
struct V[n: Int](Movable):
    var x: Int
def g[n: Int](v: V[n + n]) -> Int:
    return v.x
def f[n: Int](v: V[2 * n]) -> Int:
    return g[n](v)
def main():
    print(f[3](V[6](8)))
"
  ["8"]

-- A claim holds when it is known, or when an equal claim is in scope.
#guard prints "def g[n: Int]() where n > 0:
    print(n)
def f[n: Int]() where n > 0:
    g[n]()
def h[n: Int]():
    comptime if n > 0:
        g[n]()
def main():
    f[1]()
    h[2]()
    h[0]()
"
  ["1", "2"]

-- A claim that is not proved.
#guard rejected "def g[n: Int]() where n > 0:
    print(n)
def f[n: Int]():
    g[n]()
def main():
    f[1]()
"
  "unprovenConstraint" "f"

-- A value that is no constant.
#guard rejected "def f[n: Int]():
    print(n)
def main():
    var x = 3
    f[x]()
"
  "valueAsType" "main"

-- Too many arguments in brackets.
#guard rejected "def f[n: Int]():
    print(n)
def main():
    f[1, 2]()
"
  "arityMismatch" "main"

-- An argument by a name that no parameter has.
#guard rejected "def f[n: Int]():
    print(n)
def main():
    f[m=1]()
"
  "unexpectedKeyword" "main"

-- The claims of a declaration hold in the types of its own signature.
#guard prints "struct S[n: Int] where n >= 0:
    var x: Int
    def __init__(out self):
        self.x = Self.n
struct T[n: Int] where n >= 0:
    var s: S[Self.n]
    def __init__(out self):
        self.s = S[Self.n]()
    def get(self) -> S[Self.n]:
        return S[Self.n]()
def make[n: Int]() -> S[n] where n >= 0:
    return S[n]()
def main():
    print(make[4]().x, T[5]().s.x, T[6]().get().x)
"
  ["4 5 6"]

#guard rejected "struct S[n: Int] where n >= 0:
    var x: Int
def f[n: Int](s: S[n]) -> Int:
    return s.x
def main():
    print(1)
"
  "unprovenConstraint" "f"

-- In a claim `/` cuts off the fraction of a parameter, but not of a literal.
#guard prints "def f[n: Int]() where n / 2 == -2:
    print(n)
def g[n: Int]() where 7 / 2 == 3.5:
    print(n)
def main():
    f[-4]()
    f[-5]()
    g[1]()
"
  ["-4", "-5", "1"]

end MojoGrimoireTest.Comptime.Parameters
