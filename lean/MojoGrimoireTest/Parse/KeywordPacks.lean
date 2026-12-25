import MojoGrimoire.Driver.Main

/-!
Tests of functions that take arguments by other names, `var **k: X` (#1917). The rule
is checked by the probes of `tests/sweep/variadics/` and
`tests/sweep/variadic-overloads/`; this is one test of each part of it. Each verdict is
the pinned compiler's.
-/

namespace MojoGrimoireTest.Parse.KeywordPacks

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

-- The names are the keys, in the order of the text.
#guard prints "def e(n: Int) -> Int:
    print(\"e\", n)
    return n
def f(var **k: Int) raises:
    for e in k.items():
        print(e.key, e.value)
def main() raises:
    f(b=2, a=1, c=3)
" ["b 2", "a 1", "c 3"]

-- The values die at the start when nothing uses `k`.
#guard prints "struct T(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, n: Int):
        print(\"new\", n)
        self.n = n
    def __init__(out self, *, copy: Self):
        print(\"copy\", copy.n)
        self.n = copy.n + 100
    def __deinit__(deinit self):
        print(\"del\", self.n)
    def bump(mut self):
        self.n += 10
def f(var **k: T):
    print(\"f\")
def main():
    f(b=T(1), a=T(2))
" ["new 1", "new 2", "del 1", "del 2", "f"]

-- `**k` takes each name that no parameter takes, and the one that a value by position has filled.
#guard prints "struct S(Copyable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def g(self, var **k: Int):
        print(self.n, k)
def main():
    S(2).g(self=1, b=2)
" ["2 {self: 1, b: 2}"]

-- `**k^` gives all of them to another function.
#guard prints "def g(x: Int, var **k: Int):
    print(x, k)
def f(var **k: Int):
    g(1, **k^)
def main():
    f(a=1)
" ["1 {a: 1}"]

-- A copy leaves `k` as it is.
#guard prints "def g(var **k: Int):
    print(k)
def f(var **k: Int):
    g(**k.copy())
    print(len(k))
def main():
    f(a=1)
" ["{a: 1}", "1"]

-- Each value moves twice on its way in. They die in the order of the places in the table.
#guard prints "struct MV(Copyable, Movable, Comparable, Writable):
    var n: Int
    def __init__(out self, n: Int):
        print(\"new\", n)
        self.n = n
    def __init__(out self, *, copy: Self):
        print(\"copy\", copy.n)
        self.n = copy.n + 100
    def __init__(out self, *, deinit move: Self):
        print(\"move\", move.n)
        self.n = move.n
    def __deinit__(deinit self):
        print(\"del\", self.n)
    def __eq__(self, other: Self) -> Bool:
        print(\"eq\", self.n, other.n)
        return self.n == other.n
    def __lt__(self, other: Self) -> Bool:
        print(\"lt\", self.n, other.n)
        return self.n < other.n
def g(var **k: MV):
    print(\"g\", len(k))
def f(var **k: MV):
    g(**k^)
    print(\"back\")
def main():
    f(a=MV(1), b=MV(2))
" ["new 1", "new 2", "move 1", "move 1", "move 2", "move 2", "del 2", "del 1", "g 2", "back"]

-- They fill no other parameter.
#guard rejected "def g(a: Int, var **k: Int):
    print(a, k)
def f(var **k: Int):
    g(**k^)
def main():
    f(a=1)
" "badUnpack"

-- No other argument for `**k` stands beside it.
#guard rejected "def g(var **k: Int):
    print(k)
def f(var **k: Int):
    g(z=1, **k^)
def main():
    f(a=1)
" "badUnpack"

-- No copy is made by itself.
#guard rejected "def gg(x: Int, var **k: Int):
    print(x, k)
def ff(var **k: Int) raises:
    gg(1, **k)
def main() raises:
    ff(a=1)
" "implicitCopy"

-- It takes no `Dict`.
#guard rejected "def f(var **k: Int):
    print(k)
def main():
    var d: Dict[String, Int] = {\"a\": 1}
    f(**d^)
" "typeMismatch"

-- A key that is missing.
#guard prints "def e(n: Int) -> Int:
    print(\"e\", n)
    return n
def f(var **k: Int) raises:
    try:
        print(k.pop(\"zz\"))
    except e:
        print(e)
def main() raises:
    f(b=2, a=1, c=3)
" ["DictKeyError[String]()"]

-- A loop over the pairs can change them.
#guard prints "def e(n: Int) -> Int:
    print(\"e\", n)
    return n
def f(var **k: Int) raises:
    for ref e in k.items():
        e.value += 1
    print(k)
def main() raises:
    f(b=2, a=1, c=3)
" ["{b: 3, a: 2, c: 4}"]

-- It has fewer methods than a `Dict`.
#guard rejected "def f(var **k: Int) raises:
    k.update(k.copy())
    print(k)
def main() raises:
    f(b=2, a=1, c=3)
" "unknownAttribute"

-- It has no truth value.
#guard rejected "def f(var **k: Int) raises:
    print(not k)
def main() raises:
    f(b=2, a=1, c=3)
" "missingMethod"

-- A subscript may raise.
#guard rejected "def f(var **k: Int):
    print(k[\"a\"])
def main():
    f(a=1)
" "raisingCall"

-- A static method.
#guard prints "struct S:
    @staticmethod
    def g(var **k: Int):
        print(k)
def main():
    S.g(a=1)
" ["{a: 1}"]

-- A method of a trait.
#guard prints "trait W2:
    def g(self, var **k: Int): ...
struct S(W2):
    def __init__(out self):
        pass
    def g(self, var **k: Int):
        print(k)
def h[X: W2](x: X):
    x.g(a=1)
def main():
    h(S())
" ["{a: 1}"]

-- A call of a value.
#guard prints "struct S:
    def __init__(out self):
        pass
    def __call__(self, var **k: Int) -> Int:
        return len(k)
def main():
    print(S()(a=1, b=2))
" ["2"]

-- Names in a call of a value without `**k`.
#guard prints "struct S:
    def __init__(out self):
        pass
    def __call__(self, a: Int, b: Int = 3) -> Int:
        return a * 10 + b
def main():
    print(S()(1, b=2))
    print(S()(b=1, a=2))
    print(S()(a=2))
    var s = S()
    print(s(b=2, a=1))
" ["12", "21", "23", "12"]

-- Names in backticks.
#guard prints "def ff(var **k: Int) raises:
    print(k, k[\"if\"])
    for x in k:
        print(x)
def main() raises:
    ff(`if`=1, `x`=2)
" ["{if: 1, x: 2} 1", "if", "x"]

-- A declaration without `**k` or `*xs` comes first.
#guard prints "struct C(ImplicitlyCopyable, Comparable, Writable):
    var n: Int
    var id: Int
    def __init__(out self, n: Int, id: Int = 0):
        print(\"new\", n, id)
        self.n = n
        self.id = id
    def __init__(out self, *, copy: Self):
        print(\"copy\", copy.n, copy.id)
        self.n = copy.n
        self.id = copy.id + 100
    def __deinit__(deinit self):
        print(\"del\", self.n, self.id)
    def __eq__(self, other: Self) -> Bool:
        print(\"eq\", self.n, self.id, other.n, other.id)
        return self.n == other.n
    def __lt__(self, other: Self) -> Bool:
        print(\"lt\", self.n, self.id, other.n, other.id)
        return self.n < other.n
def f(a: Int):
    print(\"A\")
def f(*a: Int):
    print(\"C\")
def main():
    f(1)
" ["A"]

end MojoGrimoireTest.Parse.KeywordPacks
