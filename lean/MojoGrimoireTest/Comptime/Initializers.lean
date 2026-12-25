import MojoGrimoire.Driver.Main

/-!
Tests of initializers with parameters in brackets of their own (#1917). The rule
is checked by the probes of `tests/sweep/variadic-overloads/`; this is one test of
each part of it. Each verdict is the pinned compiler's, but for what the
specification does not cover.
-/

namespace MojoGrimoireTest.Comptime.Initializers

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

-- An initializer for `Int` is a better fit for an `Int` than one for any type.
#guard prints "struct Sx(Copyable, Writable):
    var v: Int
    def __init__(out self, x: Int):
        print(\"int\")
        self.v = 1
    def __init__[A7: Copyable & Deinitable & Writable](out self, x: A7):
        print(\"gen\", x)
        self.v = 1
def main():
    print(Sx(3))
    print(Sx(\"a\"))
    print(Sx(2.5))
    var i = 4
    print(Sx(i))
" ["int", "Sx(v=1)", "gen a", "Sx(v=1)", "gen 2.5", "Sx(v=1)", "int", "Sx(v=1)"]

-- The struct has parameters in brackets too.
#guard prints "struct Bx[Tt: Copyable & Deinitable & Writable](Copyable):
    var v: Self.Tt
    def __init__(out self, var v: Self.Tt, u: Int):
        print(\"one\")
        self.v = v^
    def __init__[U: Writable](out self, var v: Self.Tt, u: U):
        print(\"in\", u)
        self.v = v^
def main():
    print(Bx(1, 1).v)
    print(Bx(1, \"z\").v)
    print(Bx[Int](1, 2.5).v)
" ["one", "1", "in z", "1", "in 2.5", "1"]

-- Methods and other values of the struct construct with it.
#guard prints "struct Bx[A7: Copyable & Deinitable & Writable](Copyable):
    var v: Self.A7
    def __init__(out self, v: Self.A7):
        self.v = v.copy()
    def __init__[B7: Writable](out self, v: Self.A7, w: B7):
        print(\"w\", w)
        self.v = v.copy()
    def pair[C7: Writable](self, c: C7) -> Self:
        return Self(self.v, c)
def main():
    var b = Bx(3, \"x\")
    print(b.v)
    var c = Bx[String](\"q\", 2.5)
    print(c.pair(True).v, Bx(\"z\").v)
" ["w x", "3", "w 2.5", "w True", "q z"]

-- It competes with the one that `@fieldwise_init` gives.
#guard prints "@fieldwise_init
struct Sx(Copyable, Writable):
    var v: Int
    def __init__[A7: Copyable & Deinitable & Writable](out self, x: A7, y: Int):
        self.v = 9
def main():
    print(Sx(1))
    print(Sx(1, 2))
" ["Sx(v=1)", "Sx(v=9)"]

-- That one needs no default value, so it fits better.
#guard prints "@fieldwise_init
struct Sx(Copyable):
    var v: Int
    def __init__[n: Int = 3](out self, a: Int, b: Int = 4):
        self.v = n
def main():
    print(Sx(3).v)
" ["3"]

-- One that repeats the types of the fields is a second declaration of that one.
#guard rejected "@fieldwise_init
struct Sx(Copyable):
    var v: Int
    def __init__[n: Int = 3](out self, *, v: Int):
        self.v = n
def main():
    print(Sx(3).v)
" "duplicate"

-- Two that differ in the name of the parameter alone are one.
#guard rejected "struct Sx(Copyable, Writable):
    var v: Int
    def __init__[A7: Copyable & Deinitable & Writable](out self, x: A7):
        self.v = 9
    def __init__[B7: Copyable & Deinitable & Writable](out self, y: B7):
        self.v = 1
def main():
    print(Sx(1))
" "duplicate"

-- Brackets give the value, and fields may be initialized under a condition on it.
#guard prints "struct Sx(Copyable, Writable):
    var v: Int
    def __init__[b: Bool](out self):
        comptime if b:
            self.v = 1
        else:
            self.v = 2
def main():
    print(Sx.__init__[True](), Sx.__init__[b=False]())
" ["Sx(v=1) Sx(v=2)"]

-- A claim that does not hold leaves the call without an initializer.
#guard rejected "struct Sx(Copyable, Writable):
    var v: Int
    def __init__[n: Int](out self) where n > 3:
        self.v = n
def main():
    print(Sx.__init__[4]())
    print(Sx.__init__[2]())
" "noMatchingInit"

-- So does a missing argument.
#guard rejected "struct Sx(Copyable, Writable):
    var v: Int
    def __init__[A7: Copyable & Deinitable & Writable](out self, x: A7):
        print(\"in\", x)
        self.v = 1
def main():
    print(Sx())
" "noMatchingInit"

-- So does a parameter that nothing tells.
#guard rejected "struct Sx(Copyable, Writable):
    var v: Int
    def __init__[A7: Copyable](out self, x: Int):
        self.v = x
def main():
    print(Sx(3))
" "noMatchingInit"

-- Constants, default values and keywords.
#guard prints "struct Sx(ImplicitlyCopyable, Writable):
    var v: Int
    def __init__[A7: Writable & Deinitable & Copyable](out self, x: A7, y: Int = 5):
        self.v = y
    def __init__(out self, x: Int):
        self.v = x
    def __init__(out self, *, z: Int = 8):
        self.v = z
comptime A = Sx(\"a\")
comptime B = Sx(2)
comptime D = Sx()
def main():
    print(A, B, D)
    print(Sx(\"b\", 7), Sx(z=3), Sx(4))
" ["Sx(v=5) Sx(v=2) Sx(v=8)", "Sx(v=7) Sx(v=3) Sx(v=4)"]

-- Any number of arguments.
#guard prints "struct Sx(Copyable, Writable):
    var v: Int
    def __init__[A7: Copyable & Deinitable & Writable](out self, *xs: A7):
        print(\"in\", len(xs))
        self.v = len(xs)
def main():
    print(Sx(1, 2))
    print(Sx(\"a\"))
" ["in 2", "Sx(v=2)", "in 1", "Sx(v=1)"]

-- `S(copy=x)` copies.
#guard prints "struct Sx(Copyable, Writable):
    var v: Int
    def __init__[A7: Copyable & Deinitable & Writable](out self, x: A7):
        print(\"in\", x)
        self.v = 1
def main():
    var a = Sx(1)
    var b = Sx(copy=a)
    print(b)
" ["in 1", "Sx(v=1)"]

-- A body is checked whether or not a call reaches it.
#guard rejected "struct Sx(Copyable, Writable):
    var v: Int
    def __init__[A7: Writable](out self, x: A7):
        print(\"one\", x)
def main():
    print(3)
" "uninitializedAtExit"

-- It may raise.
#guard rejected "struct Sx(Copyable, Writable):
    var v: Int
    def __init__[A7: Copyable & Deinitable & Writable](out self, x: A7) raises:
        self.v = 1
def main():
    print(Sx(\"a\"))
" "raisingCall"

-- A constant that a call must make before another argument of an initializer with
-- `*xs` is not covered.
#guard rejected "struct S(Copyable):
    var v: Int
    def __init__[T: Writable](out self, a: T, *b: String):
        self.v = 0
def main():
    comptime N = \"k\"
    var s = S(N, String(\"u\"))
" "outside: a constant before other arguments of an initializer with `*xs` and parameters in brackets"

-- An `@implicit` one converts an argument whose type gives its parameters.
#guard prints "struct S(Copyable):
    var v: Int
    @implicit
    def __init__[T: Writable](out self, x: T):
        self.v = 0
def take(s: S):
    print(s.v)
def main():
    print(S(1).v)
    take(1)
    take(\"a\")
" ["0", "0", "0"]

end MojoGrimoireTest.Comptime.Initializers
