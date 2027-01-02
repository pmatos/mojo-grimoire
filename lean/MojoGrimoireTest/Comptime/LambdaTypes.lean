import MojoGrimoire.Driver.Main
import MojoGrimoireTest.SourceText

/-!
Tests of function types with origins, of `type_of(f)` in brackets and of default values that are functions (#2504).
The rule is checked by the probes of `tests/sweep/lambda-forms*/`. Each verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.LambdaTypes

open MojoGrimoire.Parse
open MojoGrimoireTest.SourceText

-- An origin in brackets is the same as one with no name, when it comes first.
#guard prints "def app[F: def(Pointer[Int, _], Pointer[Int, _]) -> Int](f: F):
    var n = 3
    var m = 3
    print(f(Pointer(to=n), Pointer(to=m)))
def k[o: Origin](p: Pointer[Int, o], q: Pointer[Int, _]) -> Int: return p[] + q[]
def main(): app(k)
"
  ["6"]
#guard rejected "def app[F: def(Pointer[Int, _], Pointer[Int, _]) -> Int](f: F):
    var n = 3
    var m = 3
    print(f(Pointer(to=n), Pointer(to=m)))
def k[o: Origin](p: Pointer[Int, _], q: Pointer[Int, o]) -> Int: return p[] + q[]
def main(): app(k)
"
  "typeMismatch"
#guard prints "def app[F: def[o: Origin](ref[o] String) -> Int](f: F):
    var s = String(\"abc\")
    print(f(s))
def k[o: Origin](ref[o] s: String) -> Int: return s.byte_length()
def main(): app(k)
"
  ["3"]

-- The type of a function in brackets. The `lambda` that is the default value is of another type.
#guard prints "def h(x: Int) -> Int: return x * 7
def f[F: def(Int) -> Int](v: Int, g: F = lambda a: a + 1) -> Int: return g(v)
def main(): print(f[type_of(h)](4, h), f(4))
"
  ["28 5"]
#guard rejected "def h(x: Int) -> Int: return x * 7
def f[F: def(Int) -> Int](v: Int, g: F = lambda a: a + 1) -> Int: return g(v)
def main(): print(f[type_of(h)](4))
"
  "typeMismatch"

-- A default value that takes `*xs`.
#guard prints "def k(*xs: Int) -> Int: return len(xs)
def f(g: def(*x: Int) thin -> Int = k) -> Int: return g(1, 2, 3)
def main(): print(f())
"
  ["3"]

-- `map` over a closure that holds a variable.
#guard prints "def main():
    var k = 3
    var xs: List[Int] = [1, 2, 3]
    print(List(map(xs, lambda (x: Int) {var k} -> Int: x + k)))
"
  ["[4, 5, 6]"]

-- A function may rely on what a struct asks of a parameter that the type of its argument leaves open.
#guard prints "struct B[n: Int]() where n > 0:
    var v: Int
    def __init__(out self): self.v = 4
def k(x: B[_]) -> Int: return x.v
def main(): print(k(B[2]()))
"
  ["4"]

-- Messages of the claims of a function inside another one.
#guard prints "def main():
    def f[w: Int]() where (w > 0, \"low\") where w < 9 else \"high\": print(w)
    f[3]()
"
  ["3"]

-- A function with a `where` that holds and no brackets is a value as any other is (#2570).
#guard prints "def app[F: def(Int) -> Int](f: F) -> Int: return f(3)
def k(x: Int) -> Int where 1 > 0: return x
def main():
    var f = k
    print(app(k), f(4))
"
  ["3 4"]
#guard prints "def app(f: def(Int) thin -> Int) -> Int: return f(3)
def mid[n: Int]() -> Int where n > 0:
    def inner(x: Int) -> Int where n > 0: return x + n
    return app(inner)
def main(): print(mid[2]())
"
  ["5"]
#guard rejected "def app(f: def(Int) thin -> Int) -> Int: return f(3)
def k(x: Int) -> Int where 1 < 0: return x
def main(): print(app(k))
"
  "typeMismatch"

end MojoGrimoireTest.Comptime.LambdaTypes
