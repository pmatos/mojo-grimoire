import MojoGrimoire.Driver.Main
import MojoGrimoireTest.SourceText

/-!
Tests of the forms of `lambda` and of function types with parameters in brackets (#2504). The rule
is checked by the probes of `tests/sweep/lambda-forms*/`; this is one test of each part of it. Each
verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.LambdaForms

open MojoGrimoire.Parse
open MojoGrimoireTest.SourceText

-- A `lambda` with parameters in brackets, held by a variable and as a constant.
#guard prints "comptime add = lambda [n: Int](x: Int) -> Int: x + n
def main():
    var k = 2
    var f = lambda [n: Int](x: Int) {var k} -> Int: x * n + k
    print(f[3](4), add[1](6))
"
  ["14 7"]

-- A default value takes its types from the parameter, and a call may give another one.
#guard prints "def f[F: def(Int) -> Int, //](x: Int, g: F = lambda a: a + 1) -> Int: return g(x)
def main():
    print(f(3), f(3, lambda a: a * 10))
"
  ["4 30"]

-- A closure held in registers starts each call from what it captured.
#guard prints "def main():
    var n = 1
    def step() {var n} -> Int:
        n += 1
        return n
    print(step(), step(), n)
"
  ["2 2 1"]

-- One held in memory keeps the change, and a copy of it is apart.
#guard prints "def main():
    var s = String(\"a\")
    def step() {var s} -> String:
        s += \"b\"
        return s
    print(step(), step(), s)
    var other = step
    print(other(), step())
"
  ["ab abb a", "abbb abbb"]

-- A function type with parameters in brackets as a bound.
#guard prints "def app[F: def[n: Int](Int) -> Int](f: F): print(f[2](3), f[n=5](1))
def k[m: Int](x: Int) -> Int: return m * x
def main():
    app(k)
    var b = 1
    app(lambda [n: Int](x: Int) {var b} -> Int: n + x + b)
"
  ["6 5", "6 7"]

-- The same as the type of a parameter, with a claim that each use proves.
#guard rejected "comptime K = def[n: Int](Int) thin -> Int where n > 0 else \"too small\"
def app[f: K](): print(f[0](3))
def k[n: Int](x: Int) -> Int: return n * x
def main(): app[k]()
"
  "violatedConstraint"

-- Another number of parameters in brackets does not fit.
#guard rejected "def app[F: def[n: Int](Int) -> Int](f: F): print(f[2](3))
def k[n: Int, m: Int](x: Int) -> Int: return n * x
def main(): app(k)
"
  "typeMismatch"

-- An argument of an open type is a parameter with no name.
#guard prints "def app[F: def(Some[Writable]) -> None](f: F):
    f(1)
    f(\"a\")
def k[T: Writable](x: T): print(x)
def main(): app(k)
"
  ["1", "a"]

-- What such a type says is checked where it is written.
#guard rejected "def app[F: def[w: Zed](Int) -> Int](f: F): pass
def main(): print(\"ok\")
"
  "unknownVariable"

-- A function type that is not `thin` is no type of an element. An unknown name in it comes first.
#guard rejected "def main(): print(len(List[def[n: Int](Int) -> Int](capacity=3)))
"
  "typeMismatch"
#guard rejected "def main(): print(len(List[def[n: Int](Int) -> Int]()))
"
  "typeMismatch"
#guard rejected "def main(): print(len(List[def(Nope) -> Int]()))
"
  "unknownVariable"

-- A call through a trait takes the default value of the trait.
#guard prints "trait Tr:
    def go[F: def(Int) -> Int, //](self, v: Int, g: F = lambda x: x + 1) -> Int: ...
struct S(Tr):
    def __init__(out self): pass
    def go[F: def(Int) -> Int, //](self, v: Int, g: F = lambda x: x + 2) -> Int: return g(v)
def run[T: Tr](t: T) -> Int: return t.go(1)
def main(): print(S().go(1), run(S()))
"
  ["3 2"]

-- What the other arguments tell comes before the types of the `lambda`.
#guard prints "def app[T: AnyType, //, F: def[n: Int](T) -> None](x: T, f: F): f[3](x)
def go[T: Writable](x: T): app(x, lambda [n](y): print(n, y))
def main():
    go(3)
    go(\"a\")
"
  ["3 3", "3 a"]

-- Two closures of one name and body: each is in registers or in memory by its own declaration.
#guard prints "def a[T: Copyable](w: T):
    var n = 1
    def step() {var n, imm w} -> Int:
        n += 1
        return n
    print(step(), step())
def b(w: Int):
    var n = 1
    def step() {var n, imm w} -> Int:
        n += 1
        return n
    print(step(), step())
def main():
    a(5)
    b(5)
"
  ["2 3", "2 2"]

-- Two parameters that stand for one closure are called by their own bounds.
#guard prints "def app[F: def[a: Int = 1](Int) -> Int, G: def[b: Int = 2](Int) -> Int](f: F, g: G):
    print(f(10), g(10), f[a=3](10), g[b=4](10))
def main():
    var k = 0
    def c[n: Int](x: Int) {var k} -> Int: return x * n + k
    app(c, c)
"
  ["10 20 30 40"]
#guard prints "def app[F: def(x: Int, y: Int) -> Int, G: def(y: Int, x: Int) -> Int](f: F, g: G):
    def inner() {imm f, imm g} -> Int: return f(x=10, y=3) * 100 + g(x=10, y=3)
    print(f(x=10, y=3), g(x=10, y=3), inner())
def main():
    var k = 0
    def c(a: Int, b: Int) {var k} -> Int: return a - b + k
    app(c, c)
"
  ["7 -7 693"]

-- The words of a text and the name of a parameter name nothing.
#guard prints "def app[f: def[n: Int](app: Int) thin -> Int where n > 0 else \"app with n\"](x: Int) -> Int: return f[2](x)
def main(): print(app[lambda [n](x): x * n](4))
"
  ["8"]

-- Equal arguments have the types of their own parameters.
#guard prints "def pipe[F: def(Int) -> String, G: def(Float64) -> String](f: F, g: G): print(f(3), g(2.5))
def main(): pipe(lambda x: String(x), lambda x: String(x))
"
  ["3 2.5"]

-- A constant gives a `lambda` its types as the function that it names does.
#guard prints "def go(f: def(Int) thin -> Int, x: Int) -> Int: return f(x)
def main():
    comptime named = go
    comptime once = lambda [F: def(Int) -> Int](f: F, x: Int) -> Int: f(x)
    print(named(lambda a: a * a, 3), once(lambda a: a + a, 3))
"
  ["9 6"]

-- A `lambda` in a branch that returns.
#guard prints "def pick(b: Bool) -> def(Int) thin -> Int:
    if b: return lambda x: x + 1
    return lambda x: x - 1
def main(): print(pick(True)(5), pick(False)(5))
"
  ["6 4"]

/-- Whether the program `source` is printed as a text that says the same. -/
private def roundTrips (source : String) : Bool := (parseLines source).toOption.any (·.1.roundTrips)

-- The brackets of a `lambda` are printed with their kinds, bounds and default values.
#guard roundTrips "def main():
    var f = lambda [T: Copyable & Writable, //, n: Int = 2, *, b: Bool](x: T) -> Int: n
    comptime g = lambda [*ns: Int](x): x
"

-- A constant of a function type is called as the type says, and its claim is proved.
#guard prints "def g[n: Int](x: Int) -> Int: return n * x
def main():
    comptime k: def[w: Int = 5](y: Int) thin -> Int = g
    print(k(y=3), k[w=2](4))
"
  ["15 8"]
#guard rejected "def g[n: Int](x: Int) -> Int: return n * x
def main():
    comptime k: def[w: Int](Int) thin -> Int where w > 0 = g
    print(k[0](4))
"
  "violatedConstraint"

-- The body of a `lambda` is no assignment, so the `lambda` is a target. An error of the value comes first.
#guard rejected "def main():
    var x = 3
    var f = lambda () {mut x}: x = 4
"
  "immutablePlace"
#guard rejected "def main():
    var x = 3
    var f = lambda () {mut x}: x = nope
"
  "unknownVariable"

-- A `lambda` with another number of arguments fits no declaration, or the one that takes as many.
#guard rejected "def go(f: def(Int) thin -> Int) -> Int: return f(3)
def main(): print(go(lambda a, b: a))
"
  "typeMismatch"
#guard prints "def go(f: def(Int) thin -> Int): print(1)
def go(f: def(Int, Int) thin -> Int): print(2)
def main():
    go(lambda a, b: a)
    go(lambda a: a)
"
  ["2", "1"]

-- The claim after `where` may stand on a deeper line.
#guard prints "comptime K = def[w: Int](Int) thin -> Int where
    w > 0
def app[f: K](): print(f[2](3))
def k[n: Int](x: Int) -> Int: return n * x
def main(): app[k]()
"
  ["6"]

-- The declared type stays with the function, under a new name, in what brackets leave and in a struct.
#guard prints "def k[w: Int, z: Int = 1](x: Int) -> Int: return 100 * w + 10 * z + x
struct S[g: def[a: Int, b: Int = 7](y: Int) thin -> Int]:
    @staticmethod
    def go(): print(Self.g[b=2, a=4](y=3))
def main():
    comptime f: def[a: Int, b: Int = 7](y: Int) thin -> Int = k
    comptime g = f
    comptime h = f[2]
    print(g[b=3, a=1](y=5), h(4))
    S[k].go()
"
  ["135 274", "423"]

-- Arguments by name run in the order of the call.
#guard prints "def e(n: Int) -> Int:
    print(n)
    return n
def k[n: Int](x: Int, y: Int): print(n, x, y)
def main():
    comptime f: def[n: Int](a: Int, b: Int) thin -> None = k
    comptime g: def(a: Int, b: Int) thin -> None = k[7]
    f[5](b=e(1), a=e(2))
    g(b=e(3), a=e(4))
"
  ["1", "2", "5 2 1", "3", "4", "7 4 3"]

-- Two variables of one name follow each the bound of its own value.
#guard prints "def app[F: ImplicitlyCopyable & def(x: Int, y: Int) -> Int, G: ImplicitlyCopyable & def(y: Int, x: Int) -> Int](f: F, g: G):
    if True:
        var h = f
        print(h(x=10, y=3))
    if True:
        var h = g
        print(h(x=10, y=3))
def main():
    var k = 0
    def c(a: Int, b: Int) {var k} -> Int: return a - b + k
    app(c, c)
"
  ["7", "-7"]

-- The other arguments choose the declaration that gives a `lambda` its types.
#guard prints "def go[F: def(Int) -> Int](f: F, x: Int): print(1, f(x))
def go[F: def(String) -> Int](f: F, x: String): print(2, f(x))
def main():
    go(lambda a: 5, 4)
    go(lambda a: a.byte_length(), String(\"abc\"))
"
  ["1 5", "2 3"]
#guard rejected "def go[F: def(Int) -> Int](f: F): print(1, f(4))
def go[F: def(String) -> Int](f: F): print(2)
def main(): go(lambda a: 5)
"
  "ambiguousCall"

end MojoGrimoireTest.Comptime.LambdaForms
