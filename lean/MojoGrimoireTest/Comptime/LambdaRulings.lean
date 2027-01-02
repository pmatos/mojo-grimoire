import MojoGrimoire.Driver.Main
import MojoGrimoireTest.SourceText

/-!
Tests of lambdas and function types where the semantics does not follow the pinned compiler, by D-0038 to D-0044 of
`docs/conformance/decision-log.md` (#2504), each beside a program on which both agree. The programs of the rulings are in
`tests/conformance/functions/lambda_d00*.cases.json`.
-/

namespace MojoGrimoireTest.Comptime.LambdaRulings

open MojoGrimoireTest.SourceText

-- D-0038: a bound does not forget the clause of a function.
#guard rejected "def app[F: def(Int) -> Int](f: F) -> Int: return f(3)
def k(x: Int) -> Int where 1 < 0: return x
def main(): print(app(k))
"
  "typeMismatch"
#guard rejected "def app[F: def[w: Int](Int) -> Int](f: F) -> Int: return f[0](3)
def k[w: Int](x: Int) -> Int where w > 0: return x
def main(): print(app(k))
"
  "typeMismatch"
#guard prints "def app[F: def[w: Int](Int) -> Int](f: F) -> Int: return f[0](3)
def k[w: Int](x: Int) -> Int where True: return x
def main(): print(app(k))
"
  ["3"]

-- D-0039: a `lambda` that owns a list moves into a variable. Its copy is still an error.
#guard prints "def main():
    var xs: List[Int] = [1, 2]
    var f = lambda {var xs^} -> Int: len(xs)
    var g = f^
    print(g())
"
  ["2"]
#guard rejected "def main():
    var xs: List[Int] = [1, 2]
    var f = lambda {var xs^} -> Int: len(xs)
    var g = f
    print(g(), f())
"
  "implicitCopy"

-- D-0040: the result of a `lambda` may name a parameter of its brackets.
#guard prints "def main():
    var f = lambda [n: Int](x: Int): Array[Int, n](fill=x)
    var same = lambda [T: ImplicitlyCopyable & Deinitable & Writable](x: T): x
    print(f[2](7), same(3))
"
  ["[7, 7] 3"]

-- D-0041: a bound given by a name.
#guard prints "comptime Shown = Writable & Copyable
def app[F: def[T: Writable & Copyable](T)](f: F): f(3)
def show[T: Shown](x: T): print(x)
def main(): app(show)
"
  ["3"]

-- D-0042: a name for a function type gives a `lambda` its types, but a conditional value never does.
#guard prints "comptime Fold = def(Int, Int) thin -> Int
def app(g: Fold) -> Int: return g(3, 4)
def main(): print(app(lambda x, y: x * y))
"
  ["12"]
#guard rejected "comptime Fold = def(Int, Int) thin -> Int
def app(g: Fold) -> Int: return g(3, 4)
def main(): print(app((lambda x, y: x) if 1 < 2 else (lambda x, y: y)))
"
  "invalidType"

-- D-0043: a function with a function as its parameter. One that a parameter in brackets names still fits no bound.
#guard prints "def app[F: def[g: def(Int) thin -> Int](Int) -> Int](f: F) -> Int: return f[two](3)
def two(x: Int) -> Int: return 2 * x
def k[g: def(Int) thin -> Int](x: Int) -> Int: return g(x)
def main(): print(app(k))
"
  ["6"]
#guard rejected "def app[F: def(Int) -> Int](f: F) -> Int: return f(3)
def mid[g: def(Int) thin -> Int]() -> Int: return app(g)
def two(x: Int) -> Int: return 2 * x
def main(): print(mid[two]())
"
  "typeMismatch"

-- D-0044: any number of parameters with no name.
#guard prints "def app[F: def[Int, Bool](Int) -> Int](f: F) -> Int: return f[2, True](3)
def k[a: Int, b: Bool](x: Int) -> Int: return a * x
def main(): print(app(k))
"
  ["6"]

end MojoGrimoireTest.Comptime.LambdaRulings
