import MojoGrimoire.Driver.Main

/-!
Tests of function values that take any number of arguments, `def(*Int) thin` (#1917), and of
the moves and types that go with them. The rule is checked by the probes `vl_*` of
`tests/sweep/variadics/`; this is one test of each part of it. Each verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Parse.VariadicValues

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

-- A value is called with any number of arguments.
#guard prints "def f(*a: Int) -> Int:
    return len(a)
def main():
    var g = f
    print(g(), g(1), g(1, 2), g(1, 2, 3))
" ["0 1 2 3"]

-- With names of its own.
#guard prints "def f(*a: Int, var **k: Int) -> Int:
    return len(a) * 10 + len(k)
def main():
    var g = f
    print(g(), g(1), g(1, x=2), g(y=1, z=3))
" ["0 10 11 2"]

-- The default values are those of the type.
#guard prints "def f(*a: Int, k: Int = 7):
    print(len(a), k)
def h(g: def(*Int, k: Int = 9) thin -> None):
    g(1)
def main():
    h(f)
" ["1 9"]

-- `*xs` goes on to a value.
#guard prints "def f(*a: Int):
    print(len(a))
def h(*b: Int):
    var g = f
    g(*b)
def main():
    h(1, 2)
" ["2"]

-- A field.
#guard prints "def f(*a: Int) -> Int:
    return len(a)
@fieldwise_init
struct S:
    var g: def(*Int) thin -> Int
def main():
    var s = S(f)
    print(s.g(1, 2, 3))
" ["3"]

-- Inside another type.
#guard prints "def f(*a: Int):
    print(len(a))
def main():
    var l: Optional[def(*Int) thin -> None] = f
    l.value()(1, 2)
" ["2"]

-- One that raises.
#guard prints "def e(n: Int) -> Int:
    print(\"e\", n)
    return n
def f(*a: Int) raises:
    if len(a) == 2:
        raise Error(\"two\")
    print(len(a))
def main():
    var g = f
    try:
        g(1)
        g(1, 2)
    except e:
        print(e)
" ["1", "two"]

-- Another name for the first parameter.
#guard prints "def h(g: def(x: Int, *a: Int) thin -> Int):
    print(g(1), g(1, 2))
def f(y: Int, *a: Int) -> Int:
    return y + len(a)
def main():
    h(f)
" ["1 2"]

-- A parameter less.
#guard rejected "def f(x: Int, *a: Int) -> Int:
    return len(a)
def h(g: def(*Int) thin -> Int) -> Int:
    return g(1)
def main():
    print(h(f))
" "typeMismatch"

-- A type that may raise.
#guard rejected "def f(*a: Int):
    print(\"f\")
def h(g: def(*Int) raises thin -> None) raises:
    g(1)
def main() raises:
    h(f)
" "typeMismatch"

-- A variable at its last use is moved into the place for `*xs`, in its turn among the copies.
#guard prints "struct Z(Copyable, ImplicitlyCopyable):
    var n: Int
    @implicit
    def __init__(out self, n: Int):
        self.n = n
    def __init__(out self, *, copy: Self):
        self.n = copy.n + 100
        print(\"copy\", self.n)
    def __init__(out self, *, deinit move: Self):
        self.n = move.n + 1000
        print(\"move\", self.n)
    def __deinit__(deinit self):
        print(\"del\", self.n)
def f(var *b: Z):
    print(\"f\", len(b))
def main():
    var x: Z = 1
    var y: Z = 2
    f(x, y)
    f(y)
    print(\"end\")
" ["move 1001", "copy 102", "del 102", "del 1001", "f 2", "move 1002", "del 1002", "f 1", "end"]

-- So it is for each `var` parameter of a call through a value.
#guard prints "struct Z(Copyable, ImplicitlyCopyable):
    var n: Int
    @implicit
    def __init__(out self, n: Int):
        self.n = n
    def __init__(out self, *, copy: Self):
        self.n = copy.n + 100
        print(\"copy\", self.n)
    def __init__(out self, *, deinit move: Self):
        self.n = move.n + 1000
        print(\"move\", self.n)
    def __deinit__(deinit self):
        print(\"del\", self.n)
def f(var a: Z, var b: Z, c: Int = 1):
    print(\"f\", a.n, b.n)
def main():
    var g = f
    var x: Z = 1
    var y: Z = 2
    g(x, y)
    g(y, 7)
    print(\"end\")
" ["move 1001", "copy 102", "f 1001 102", "del 102", "del 1001", "move 1002", "f 1002 7", "del 7", "del 1002", "end"]

-- A plain call takes it as it is.
#guard prints "struct Z(Copyable, ImplicitlyCopyable):
    var n: Int
    @implicit
    def __init__(out self, n: Int):
        self.n = n
    def __init__(out self, *, copy: Self):
        self.n = copy.n + 100
        print(\"copy\", self.n)
    def __init__(out self, *, deinit move: Self):
        self.n = move.n + 1000
        print(\"move\", self.n)
    def __deinit__(deinit self):
        print(\"del\", self.n)
def f(var a: Z, var b: Z):
    print(\"f\", a.n, b.n)
def main():
    var x: Z = 1
    var y: Z = 2
    f(x, y)
    print(\"end\")
" ["f 1 2", "del 2", "del 1", "end"]

-- The parameters die in the order of the text, the last one first.
#guard prints "struct Z(Copyable, ImplicitlyCopyable):
    var n: Int
    @implicit
    def __init__(out self, n: Int):
        self.n = n
    def __init__(out self, *, copy: Self):
        self.n = copy.n + 100
        print(\"copy\", self.n)
    def __init__(out self, *, deinit move: Self):
        self.n = move.n + 1000
        print(\"move\", self.n)
    def __deinit__(deinit self):
        print(\"del\", self.n)
def f(var a: Z, var *b: Z, var c: Z):
    print(\"f\", a.n, b[0].n, c.n)
def main():
    var x: Z = 1
    var y: Z = 2
    var z: Z = 3
    f(x, y, c=z)
    print(x.n,y.n,z.n)
    print(\"end\")
" ["copy 102", "copy 101", "copy 103", "f 101 102 103", "del 103", "del 102", "del 101", "1 2 3", "del 3", "del 2", "del 1", "end"]

-- Two functions with one list of parameters.
#guard prints "def f(*a: Int):
    print(\"f\")
def f2(*a: Int):
    print(\"f2\")
def main():
    var g = f if len([1]) == 1 else f2
    g(1)
" ["f"]

-- With other names.
#guard rejected "struct Z(Copyable, ImplicitlyCopyable):
    var n: Int
    @implicit
    def __init__(out self, n: Int):
        self.n = n
    def __init__(out self, *, copy: Self):
        self.n = copy.n + 100
        print(\"copy\", self.n)
    def __init__(out self, *, deinit move: Self):
        self.n = move.n + 1000
        print(\"move\", self.n)
    def __deinit__(deinit self):
        print(\"del\", self.n)
def f(a: Z):
    print(\"f\")
def f2(b: Z):
    print(\"f2\")
def main():
    var g = f if len([1]) == 1 else f2
    g(1)
" "typeMismatch"

-- A type is expected.
#guard prints "def f(*a: Int):
    print(\"f\")
def f2(*b: Int):
    print(\"f2\")
def main():
    var g: def(*Int) thin -> None = f if len([1]) == 1 else f2
    g(1)
" ["f"]

-- An argument expects none.
#guard rejected "def f(*a: Int):
    print(\"f\")
def f2(*b: Int):
    print(\"f2\")
def h(g: def(*Int) thin -> None):
    g(1)
def main():
    h(f if len([1]) == 1 else f2)
" "typeMismatch"

-- A variable gives its type.
#guard prints "def f(a: Int):
    print(\"f\")
def main():
    var k: def(b: Int) thin -> None = f
    var g = f if len([1]) == 1 else k
    g(1)
" ["f"]

-- Only one may raise.
#guard prints "def f(a: Int):
    print(\"f\")
def f2(a: Int) raises:
    print(\"f2\")
def main() raises:
    var g = f if len([1]) == 1 else f2
    g(1)
" ["f"]

end MojoGrimoireTest.Parse.VariadicValues
