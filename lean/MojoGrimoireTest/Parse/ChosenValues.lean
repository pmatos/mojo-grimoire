import MojoGrimoire.Driver.Main

/-!
Tests of names that stand for functions: those of several functions, of methods, of functions
with an origin in brackets and of the prelude (#934), a pack in the type of a function
(#1917), and arguments by keyword for a value (#1740). Each expected outcome is the
compiler's (the pinned nightly), as `tests/sweep/` records it.
-/

namespace MojoGrimoireTest.Parse.ChosenValues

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

/-- Functions named alike, a struct with a method that returns a reference, and functions
that take functions. -/
private def declared (body : String) : String := s!"
struct S:
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def part(mut self) -> ref[self.n] Int:
        return self.n
def f(*xs: Int) -> Int:
    return len(xs)
def f(*xs: String) -> Int:
    return 10
def o(mut s: S) -> ref[s.n] Int:
    return s.n
def o(x: Int) -> Int:
    return x
def h(x: Int) -> Int:
    return x
def h(x: Bool) -> Int:
    return 7
def app(f: def(Bool) thin -> Int, x: Int) -> Int:
    return f(False)
def app(f: def(Int) thin -> Int, x: Bool) -> Int:
    return f(1)
def seen[p: ImmOrigin](ref[p] s: S) -> Int:
    return s.n + 1
def main():
    var s = S(1)
    {body}"

-- The expected type chooses, and a call of the value does not choose again.
#guard prints (declared "var g: def(*Int) thin -> Int = f\n    print(g(1, 2), g())") ["2 0"]
#guard prints (declared "var g: def(mut s: S) thin -> ref[s.n] Int = o\n    g(s) += 4\n    print(s.n)") ["5"]
#guard prints (declared "print(app(h, 1), app(h, True))") ["7 1"]
#guard rejected (declared "var g = f") "ambiguousCall"

-- A method and a function with an origin in brackets are values.
#guard prints (declared "var g = S.part\n    g(s) += 1\n    print(s.n)") ["2"]
#guard prints (declared "var g = seen\n    print(g(s))") ["2"]

-- So are functions of the prelude that are declared once.
#guard prints "def main():\n    var g = chr\n    print(g(65))\n    var k = abs[Int]\n    print(k(-3))" ["A", "3"]

-- The arguments of a value run in the order of the text.
#guard prints "
def e(x: Int) -> Int:
    print(x)
    return x
def f(a: Int, b: Int) -> Int:
    return a * 10 + b
def main():
    var g = f
    print(g(b=e(1), a=e(2)))" ["1", "2", "21"]

/-- A function whose parameter is a function of the types of a pack. -/
private def packed (call : String) : String := s!"
def h[*Ts: Writable](g: def(*a: *Ts) thin -> Int, *a: *Ts):
    print(g({call}))
def f(a: Int, b: String) -> Int:
    return a
def main():
    h(f, 1, \"a\")"

#guard prints (packed "*a") ["1"]
#guard rejected (packed "a[0], a[1]") "badUnpack"

-- All the arguments of a pack are one value, and comprehensions go over those of one type.
#guard prints "
def show[T: Writable](x: T):
    print(x)
def all_of[*Ts: Writable](*args: *Ts):
    show(args)
def twice(*xs: Int):
    print([x * 2 for x in xs])
def main():
    all_of(1, \"a\")
    twice(1, 2)" ["(1, a)", "[2, 4]"]

-- Braces with no names are a call of the struct that is expected, and are read in the order of the text.
#guard prints "
struct A:
    var n: Int
    def __init__(out self, n: Int, m: Int = 2):
        self.n = n * 10 + m
def e(x: Int) -> Int:
    print(x)
    return x
def f(a: A, b: Int):
    print(a.n, b)
def main():
    f({1}, 2)
    f(b=e(3), a={e(4), 5})" ["12 2", "3", "4", "45 3"]

end MojoGrimoireTest.Parse.ChosenValues
