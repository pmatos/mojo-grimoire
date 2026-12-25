import MojoGrimoire.Driver.Main

/-!
Tests of the choice among several declarations of which some have parameters in
brackets (#1917). The rule is checked by the probes of
`tests/sweep/variadic-overloads/`; this is one test of each part of it. Each
verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.Choice

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints, or the class of its error. -/
private def result (source : String) : Except String (List String) :=
  match parseSubset source with
  | .error (.rejected r) => .error (CheckError.className r.error)
  | .error (.syntax e) => .error s!"syntax: {e.message}"
  | .error (.outside o) => .error s!"outside: {o.message}"
  | .ok prog => match run prog 100000 with
    | .rejected r => .error (CheckError.className r.error)
    | .finished out => .ok out
    | _ => .error "stopped"

private def prints (source : String) (out : List String) : Bool := (result source).toOption == some out

private def rejected (source error : String) : Bool :=
  match result source with
  | .error e => e == error
  | .ok _ => false

-- A parameter of any type takes its argument in memory, so the other declaration is a better fit.
#guard prints "def f(x: Int): print(\"plain\")
def f[E: Copyable & Deinitable](x: E): print(\"any\")
def main():
    f(1)
    f(\"a\")
    f[Int](1)
" ["plain", "any", "any"]

-- A `var` parameter that needs a copy fits worse than one of any type.
#guard prints "def f(var x: Int): print(\"plain\")
def f[E: Copyable & Deinitable](x: E): print(\"any\")
def main():
    var n = 1
    f(n)
    f(\"a\")
" ["any", "any"]

-- A type parameter that is always passed in registers costs what a plain parameter does.
#guard prints "def f[E: TrivialRegisterPassable](x: E): print(\"trivial\")
def f[E: Copyable & Deinitable](x: E): print(\"any\")
def main():
    f(1)
    f(String(\"a\"))
" ["trivial", "any"]

-- The one with the fewest parameters in brackets runs, those with default values counted too.
#guard prints "def f[n: Int, m: Int = 2](x: Int): print(\"two\")
def f[n: Int](x: Int): print(\"one\")
def main():
    f[3](1)
    f[3, 4](1)
" ["one", "two"]

-- A variadic one counts as two.
#guard rejected "def f[*ns: Int](): print(\"many\")
def f[n: Int = 1, m: Int = 2](): print(\"two\")
def main():
    f[3]()
" "ambiguousCall"

-- `List[E]` is no better a fit than `E`.
#guard prints "def f[E: Copyable & Deinitable](x: List[E]): print(\"list\")
def f[E: Copyable & Deinitable](x: E): print(\"any\")
def main():
    var y = [1]
    f(y)
" ["any"]

-- Nor is a stricter bound.
#guard rejected "def f[E: Writable & Copyable](x: E): print(\"write\")
def f[E: Copyable](x: E): print(\"any\")
def main():
    f(1)
" "ambiguousCall"

-- A generic body chooses once for all types.
#guard prints "def f(x: Int): print(\"plain\")
def f[E: Copyable & Deinitable](x: E): print(\"any\")
def h[E: Copyable & Deinitable](x: E, y: Int):
    f(x)
    f(y)
def main():
    h(1, 1)
" ["any", "plain"]

-- Methods are chosen in the same way.
#guard prints "struct Qq(Copyable):
    var v: Int
    def __init__(out self):
        self.v = 0
    def f(self, x: Int): print(\"plain\", x)
    def f[n: Int](self, x: Int): print(\"value\", n + x)
    def h[E: Copyable & Deinitable](self, x: E):
        self.f(1)
        self.f[2](1)
def main():
    Qq().h(\"a\")
" ["plain 1", "value 3"]

-- `*a` takes several arguments of the type that they give.
#guard prints "def f(*a: Int): print(\"plain\", len(a))
def f[E: Copyable & Deinitable](*a: E): print(\"any\", len(a))
def main():
    f(1, 2)
    f(\"a\", \"b\", \"c\")
" ["plain 2", "any 3"]

-- A default value costs what a variable would.
#guard prints "def f[E: Copyable & Deinitable](x: E, var y: Int = 2): print(\"owned\")
def f[E: Copyable & Deinitable, n: Int = 1](x: E, y: Int = 2): print(\"read\")
def main():
    f(\"a\")
" ["read"]

-- A `ref` parameter counts as two in brackets.
#guard prints "def f(ref x: String): print(\"ref\")
def f[n: Int = 1](x: String): print(\"one\")
def main():
    var s = String(\"a\")
    f(s)
" ["one"]

#guard rejected "def f(ref x: String): print(\"ref\")
def f[n: Int = 1, m: Int = 1](x: String): print(\"two\")
def main():
    var s = String(\"a\")
    f(s)
" "ambiguousCall"

-- No declaration fits.
#guard rejected "def f(x: String): print(\"s\")
def f[E: Hashable](x: List[E]): print(\"l\")
def main():
    f(1)
" "noMatchingInit"

#guard rejected "struct Qq(Copyable):
    var v: Int
    def __init__(out self):
        self.v = 0
    def f(self, x: String): print(\"s\")
    def f[E: Hashable](self, x: List[E]): print(\"l\")
def main():
    Qq().f(1)
" "noMatchingMethod"

-- Redefinitions, whatever the names of the parameters in brackets.
#guard rejected "def f[n: Int](x: Int): print(\"a\")
def f[m: Int = 2](x: Int): print(\"b\")
def main():
    print(1)
" "duplicate"

#guard prints "def f[E: Copyable](x: E): print(\"a\")
def f[E: Writable](x: E): print(\"b\")
def main():
    print(1)
" ["1"]

#guard rejected "struct Qq(Copyable):
    var v: Int
    def __init__(out self):
        self.v = 0
    def f[E: Copyable](self, x: E): print(\"a\")
    def f[D: Copyable](self, y: D): print(\"b\")
def main():
    print(1)
" "duplicate"

-- A claim that does not hold takes a declaration out.
#guard prints "def f[n: Int]() where n > 2: print(\"big\")
def f[n: Int]() where n < 5: print(\"small\")
def main():
    f[1]()
    f[7]()
" ["small", "big"]

#guard rejected "def f[n: Int]() where n > 2: print(\"big\")
def f[n: Int]() where n < 5: print(\"small\")
def main():
    f[3]()
" "ambiguousCall"

-- A generic method of a generic struct.
#guard prints "struct Box[D: Copyable & Deinitable](Copyable):
    var v: Self.D
    def __init__(out self, v: Self.D):
        self.v = v.copy()
    def f(self, x: Self.D): print(\"own\")
    def f[E: Copyable & Deinitable](self, x: E): print(\"any\")
    def h(self):
        self.f(self.v)
        self.f(1)
def main():
    Box(\"a\").h()
" ["own", "any"]

-- The language calls these, and only a call by name finds the best fit. The `with`
-- finds the `__exit__` for errors itself (`MojoGrimoireTest.Comptime.ErrorExit`).
#guard rejected "struct M(Movable):
    def __init__(out self): pass
    def __enter__(self): pass
    def __enter__[E: Copyable = Int](self, e: E = 1): pass
    def __exit__(self): pass
def main() raises:
    with M(): print(1)
" "outside: one of several `__enter__` with parameters in brackets"

end MojoGrimoireTest.Comptime.Choice
