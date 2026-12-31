import MojoGrimoire.Driver.Main

/-!
Tests of the forms of `lambda` and of function types with parameters in brackets (#2504). The rule
is checked by the probes of `tests/sweep/lambda-forms*/`; this is one test of each part of it. Each
verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.LambdaForms

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints, or the class of its error. -/
private def result (source : String) : Except String (List String) :=
  match parseSubset source with
  | .error (.rejected r) => .error (CheckError.className r.error)
  | .error (.syntax _) => .error "syntax"
  | .error (.outside _) => .error "outside"
  | .ok prog => match run prog 100000 with
    | .rejected r => .error (CheckError.className r.error)
    | .finished out => .ok out
    | _ => .error "stopped"

private def prints (source : String) (out : List String) : Bool := (result source).toOption == some out

private def rejected (source error : String) : Bool :=
  match result source with
  | .error e => e == error
  | .ok _ => false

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

/-- Whether the program `source` is printed as a text that says the same. -/
private def roundTrips (source : String) : Bool := (parseLines source).toOption.any (·.1.roundTrips)

-- The brackets of a `lambda` are printed with their kinds, bounds and default values.
#guard roundTrips "def main():
    var f = lambda [T: Copyable & Writable, //, n: Int = 2, *, b: Bool](x: T) -> Int: n
    comptime g = lambda [*ns: Int](x): x
"

end MojoGrimoireTest.Comptime.LambdaForms
