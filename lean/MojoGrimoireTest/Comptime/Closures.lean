import MojoGrimoire.Driver.Main

/-!
Tests of functions inside functions, closures and `lambda` (#937). The rule is
checked by the probes of `tests/sweep/closures/` and
`tests/sweep/closures-types/`; this is one test of each part of it. Each
verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.Closures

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

-- A function with no capture list is a plain one. It may call itself only by a
-- name that the function around it does not have.
#guard prints "def main():
    def f(n: Int) -> Int:
        return n + 1
    print(f(f(1)))
"
  ["3"]

-- It uses no variable of the function around it.
#guard rejected "def main():
    var x = 1
    def f() -> Int:
        return x
    print(f())
"
  "notCaptured" "f__c0"

-- A closure sees later changes of what it refers to, and its own change is seen.
#guard prints "def main():
    var x = 1
    def f() {mut x}:
        x += 10
    x = 2
    f()
    print(x)
"
  ["12"]

-- What `var` captures is a copy, made where the `def` stands.
#guard prints "def main():
    var x = 1
    def f() {var x} -> Int:
        return x
    x = 2
    print(f(), x)
"
  ["1 2"]

-- The default of the list captures what the body uses and the list does not name.
#guard prints "def main():
    var x = 1
    var y = 2
    def f() {mut y, imm}:
        y += x
    f()
    print(y)
"
  ["3"]

-- At its last use `x` is passed and then copied into the closure once. What was
-- passed dies first.
#guard prints "struct T(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __init__(out self, *, copy: Self):
        self.n = copy.n + 100
    def __deinit__(deinit self):
        print(\"del\", self.n)
def ap[F: def()](f: F):
    f()
def main():
    var x = T(1)
    def f() {var x}:
        print(\"n\", x.n)
    print(\"made\")
    f()
    print(\"end\")
"
  ["del 1", "made", "n 101", "del 101", "end"]

-- `var x^` moves it there.
#guard prints "struct T(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __init__(out self, *, copy: Self):
        self.n = copy.n + 100
    def __deinit__(deinit self):
        print(\"del\", self.n)
def ap[F: def()](f: F):
    f()
def main():
    var x = T(1)
    def f() {var x^}:
        print(\"n\", x.n)
    f()
    print(\"end\")
"
  ["n 1", "del 1", "end"]

-- A closure that no statement uses dies before what was passed.
#guard prints "struct T(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __init__(out self, *, copy: Self):
        self.n = copy.n + 100
    def __deinit__(deinit self):
        print(\"del\", self.n)
def ap[F: def()](f: F):
    f()
def main():
    var x = T(1)
    def f() {var x}:
        print(\"n\", x.n)
    print(\"end\")
"
  ["del 101", "del 1", "end"]

-- Every use of a closure is one of what it refers to, which dies after the last.
#guard prints "struct T(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __init__(out self, *, copy: Self):
        self.n = copy.n + 100
    def __deinit__(deinit self):
        print(\"del\", self.n)
def ap[F: def()](f: F):
    f()
def main():
    var x = T(1)
    def f() {imm x}:
        print(\"n\", x.n)
    f()
    print(\"mid\")
    ap(f)
    print(\"end\")
"
  ["n 1", "mid", "n 1", "del 1", "end"]

-- So `x` may not be moved away before.
#guard prints "struct T(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __init__(out self, *, copy: Self):
        self.n = copy.n + 100
    def __deinit__(deinit self):
        print(\"del\", self.n)
def ap[F: def()](f: F):
    f()
def main():
    var x = T(1)
    def f() {imm x}:
        print(\"n\", x.n)
    _ = x^
    f()
"
  ["n 1", "del 1"]

-- A closure refers to what a closure that it captures refers to.
#guard prints "struct T(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __init__(out self, *, copy: Self):
        self.n = copy.n + 100
    def __deinit__(deinit self):
        print(\"del\", self.n)
def ap[F: def()](f: F):
    f()
def main():
    var x = T(1)
    def f() {mut x}:
        x.n += 1
    def g() {imm f}:
        f()
        f()
    g()
    print(\"mid\", x.n)
    g()
    print(\"end\")
"
  ["mid 3", "del 5", "end"]

-- A call passes the variables: `x` is there twice, once to be changed.
#guard rejected "def main():
    var x: List[Int] = [1]
    def f(mut y: List[Int]) {imm x}:
        y.append(len(x))
    f(x)
"
  "argumentExclusivity" "main"

-- A variable captured by `imm` is only read.
#guard rejected "def main():
    var x = 1
    def f() {imm x}:
        x = 2
    f()
"
  "immutablePlace" "closure__c1.body"

-- What the list does not capture is no variable of the body.
#guard rejected "def main():
    var x = 1
    var y = 1
    def f() {imm x} -> Int:
        return x + y
    print(f())
"
  "notCaptured" "closure__c1.body"

-- Two closures over one variable that both change it can't be passed together.
#guard rejected "def two[F: def(), G: def()](f: F, g: G):
    f()
    g()
def main():
    var x = 1
    def f() {mut x}:
        x += 1
    def g() {mut x}:
        x += 2
    two(f, g)
"
  "argumentExclusivity" "main"

-- A `lambda`, called where it stands, in a variable, and as an argument, whose
-- parameter takes its type from the function type.
#guard prints "def on[F: def(Int) -> Int](f: F) -> Int:
    return f(3)
def main():
    var x = 2
    print((lambda (a: Int) -> Int: a + 1)(1))
    var f = lambda (a: Int) {imm x} -> Int: a * x
    print(f(5), on(f), on(lambda (a) {imm x}: a - x))
"
  ["2", "10 6 1"]

-- A nested function with parameters in brackets.
#guard prints "def main():
    var x = 2
    def f[n: Int](a: Int) {imm x} -> Int:
        return a * x + n
    print(f[1](3), f[2](3))
"
  ["7 8"]

-- The captured variable of a loop is another one in each round.
#guard prints "def main():
    for i in range(3):
        def f() {var i}:
            print(i)
        f()
"
  ["0", "1", "2"]

-- A closure that raises.
#guard prints "def main():
    var x = 2
    def f() raises {imm x}:
        raise \"x\" + String(x)
    try:
        f()
    except e:
        print(e)
"
  ["x2"]

-- A closure made in a method, over its receiver.
#guard prints "struct S:
    var n: Int
    def __init__(out self):
        self.n = 1
    def go(mut self):
        def f() {mut self}:
            self.n += 1
        f()
        f()
        print(self.n)
def main():
    var s = S()
    s.go()
"
  ["3"]

-- A call through a bound follows the names and the default values that it writes.
#guard prints "def api[F: def(a: Int, b: Int = 3) -> Int](f: F) -> Int:
    return f(1) + f(b=2, a=1)
def main():
    var x = 4
    def g(c: Int, d: Int = 9) {imm} -> Int:
        return c + x * d
    def k(m: Int, n: Int) -> Int:
        return m * 100 + n
    print(api(g), api(k))
"
  ["22 205"]

-- A parameter that only its name gives fits one of that name alone.
#guard rejected "def api[F: def(a: Int, *, b: Int) -> Int](f: F) -> Int:
    return f(1, b=2)
def main():
    var x = 4
    def g(a: Int, *, c: Int) {imm} -> Int:
        return a + x * c
    print(api(g))
"
  "typeMismatch" "main"

-- A function holds one closure of a name, in separate blocks too.
#guard rejected "def main():
    var s = 1
    if s == 1:
        def h() {imm}:
            print(s)
        h()
    else:
        def h(x: Int) {imm}:
            print(s + x)
        h(1)
"
  "duplicate" "before__c4"

-- Plain functions with other parameter types may share it.
#guard prints "def main():
    var s = 1
    if s == 1:
        def h(x: Int) {imm}:
            print(s + x)
        h(1)
    if s == 1:
        def h(x: String):
            print(x)
        h(\"a\")
"
  ["2", "a"]

-- A closure captures the part of a value that a pattern names.
#guard prints "union E:
    case a(Int)
    case b()
def main():
    var n = 50
    match E.a(5):
    case .a(k):
        def g(x: Int) {imm} -> Int:
            return x + k + n
        print(g(2))
    case .b():
        pass
    def f(e: E) {imm} -> Int:
        match e:
        case .a(n):
            return n
        case .b():
            return n
    print(f(E.a(1)), f(E.b()))
"
  ["57", "1 50"]

end MojoGrimoireTest.Comptime.Closures
