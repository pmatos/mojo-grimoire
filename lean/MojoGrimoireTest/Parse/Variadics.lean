import MojoGrimoire.Driver.Main

/-!
Tests of parameters that take any number of arguments, `*xs: X` (#1917): what a
call gives them, what `xs` is, when its elements die, and which declarations and
calls are rejected. The rule is checked by the probes of `tests/sweep/variadics/`;
this is one test of each part of it. Each verdict is the pinned compiler's,
except that a program that reads past the end of `xs` stops here.
-/

namespace MojoGrimoireTest.Parse.Variadics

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

/-- A type whose values say when they are made, copied and destroyed. -/
private def made : String := "struct A(ImplicitlyCopyable, Writable):
    var n: Int
    @implicit
    def __init__(out self, n: Int):
        print(\"new\", n)
        self.n = n
    def __init__(out self, *, copy: Self):
        print(\"copy\", copy.n)
        self.n = copy.n + 100
    def __deinit__(deinit self):
        print(\"del\", self.n)
def ev(n: Int) -> Int:
    print(\"ev\", n)
    return n
"

-- A call that gives `n` arguments to `*xs: X` is a call of the function with `n`
-- parameters: each converts by itself, and the caller's values die there.
#guard prints (made ++ "def f(*xs: A):
    print(\"f\", len(xs))
def main():
    var a = A(1)
    f(a, 2, A(3))
    f()
    print(\"end\")
")
  ["new 1", "new 3", "new 2", "f 3", "del 2", "del 3", "del 1", "f 0", "end"]

-- The arguments are evaluated in the order of the text, and then those for `*xs`
-- are converted and copied before the others.
#guard prints (made ++ "def f(l: A, *xs: A, k: Int):
    print(\"f\", l.n, len(xs), k)
def main():
    f(1, 7, A(8), 9, k=ev(2))
")
  ["new 8", "ev 2", "new 7", "new 9", "new 1", "f 1 3 2", "del 1", "del 9", "del 7", "del 8"]

-- `xs` has a length, elements by index, and loops over it.
#guard prints (made ++ "def f(*xs: Int):
    print(len(xs), xs[ev(1)], xs)
    var t = 0
    for x in xs:
        t += x
    for i in range(len(xs)):
        t += xs[i] * 10
    print(t)
def main():
    f(1, 2, 3)
")
  ["ev 1", "3 2 (1, 2, 3)", "66"]

#guard prints (made ++ "def f(mut *xs: A):
    xs[0].n += 10
    for ref x in xs:
        x.n += 1
def main():
    var a = A(1)
    var b = A(2)
    f(a, b)
    print(a.n, b.n)
")
  ["new 1", "new 2", "12 3", "del 3", "del 12"]

-- The elements of a `var *xs` die together, after its last use.
#guard prints (made ++ "def f(var *xs: A):
    print(\"f\", xs[0].n)
    print(\"last\", xs[1].n)
    print(\"end\")
def main():
    var a = A(1)
    f(a, 2)
")
  ["new 1", "new 2", "f 1", "last 2", "del 2", "del 1", "end"]

#guard prints (made ++ "def f(var *xs: A):
    print(\"f\")
def main():
    f(1, 2)
")
  ["new 1", "new 2", "del 2", "del 1", "f"]

-- A loop with `var` copies each element.
#guard prints (made ++ "def f(*xs: A):
    for var x in xs:
        x.n += 1
        print(x.n)
def main():
    f(1, 2)
")
  ["new 1", "new 2", "copy 1", "102", "del 102", "copy 2", "103", "del 103", "del 2", "del 1"]

-- No element past the end can be read: the program stops.
#guard rejected (made ++ "def f(*xs: Int):
    print(xs[ev(2)])
def main():
    f(1, 2)
") "stopped"

-- `*xs` in a call gives all the elements to a `*ys` of the same kind.
#guard prints (made ++ "def g(l: Int, *ys: Int):
    print(l, ys)
def f(*xs: Int):
    g(0, *xs)
def main():
    f()
    f(1, 2)
")
  ["0 ()", "0 (1, 2)"]

#guard rejected (made ++ "def g(a: Int, b: Int):
    pass
def f(*xs: Int):
    g(*xs)
def main():
    f(1, 2)
") "badUnpack"

#guard rejected (made ++ "def g(*ys: Int):
    pass
def f(*xs: Int):
    g(0, *xs)
def main():
    f(1, 2)
") "badUnpack"

#guard rejected (made ++ "def g(*ys: String):
    pass
def f(*xs: Int):
    g(*xs)
def main():
    f(1, 2)
") "typeMismatch"

#guard rejected (made ++ "def main():
    var l = [1, 2]
    print(*l)
") "badUnpack"

-- `xs` belongs to the caller unless it is `var`.
#guard rejected (made ++ "def f(*xs: A):
    _ = xs^
def main():
    f(1)
") "transferFromBorrowed"

#guard rejected (made ++ "def f(*xs: Int):
    var ys = xs
def main():
    f(1)
") "implicitCopy"

#guard rejected (made ++ "def f(*xs: Int):
    xs[0] = 1
def main():
    f(1)
") "immutablePlace"

#guard rejected (made ++ "def f(mut *xs: Int):
    xs[0] += 1
def main():
    var a = 1
    f(a, a)
") "argumentExclusivity"

#guard rejected (made ++ "def f(mut *xs: Int):
    xs[0] += 1
def main():
    f(1)
") "immutablePlace"

#guard rejected (made ++ "def f(*xs: Int):
    print(xs[0:1])
def main():
    f(1)
") "typeMismatch"

#guard rejected (made ++ "def f(*xs: Int) -> ref [xs] Int:
    return xs[0]
def main():
    var a = 1
    print(f(a))
") "escapingReference"

#guard rejected (made ++ "def f(deinit *xs: A):
    pass
def main():
    f(1)
") "invalidConvention"

-- The parameters after `*xs` take only their names.
#guard rejected (made ++ "def f(*xs: Int, k: Int):
    pass
def main():
    f(1, 2)
") "arityMismatch"

-- In a generic function the first argument gives the type, and with none it must
-- be written.
#guard prints (made ++ "def f[X: Writable](*xs: X):
    for x in xs:
        print(x)
    print(len(xs), xs)
def main():
    f(1, 2)
    f(\"a\")
    f[Bool]()
")
  ["1", "2", "2 (1, 2)", "a", "1 (a)", "0 ()"]

#guard rejected (made ++ "def f[X: Writable](*xs: X):
    print(len(xs))
def main():
    f()
") "arityMismatch"

-- `*xs` works in initializers, subscripts, calls of a value and static methods.
#guard prints (made ++ "struct S:
    var t: Int
    @implicit
    def __init__(out self, *xs: Int):
        self.t = len(xs)
    def __getitem__(self, *i: Int) -> Int:
        return self.t * 100 + len(i)
    def __setitem__(mut self, *i: Int, v: Int):
        self.t = v + len(i)
    def __call__(self, *xs: Int) -> Int:
        return len(xs)
    @staticmethod
    def st(l: Int, *xs: Int) -> Int:
        return l + len(xs)
def main():
    var s = S(1, 2)
    print(s[1], s[1, 2, 3], s(), s(4, 5), S.st(1), S.st(1, 2))
    s[1, 2] = 7
    s[1] = s[1] + 1
    print(s.t)
    var u: S = 3
    print(u.t)
")
  ["201 203 0 2 1 2", "903", "1"]

-- A struct has `*xs` where its trait has it.
#guard prints (made ++ "trait Q:
    def f(self, *xs: Int) -> Int:
        ...
    def g(self, *xs: Int) -> Int:
        return self.f(*xs) + self.f()
struct S(Q):
    def __init__(out self):
        pass
    def f(self, *xs: Int) -> Int:
        return 10 + len(xs)
def h[X: Q](x: X) -> Int:
    return x.f(1) + x.g(1, 2)
def main():
    print(h(S()))
")
  ["33"]

#guard rejected (made ++ "trait Q:
    def f(self, *xs: Int):
        ...
struct S(Q):
    def __init__(out self):
        pass
    def f(self, x: Int):
        pass
def main():
    pass
") "traitConformance"

-- A candidate without `*xs` is before one with it, and an empty `*xs` is last.
#guard prints (made ++ "def f(a: Int):
    print(\"one\")
def f(*a: Int):
    print(\"many\")
def f(a: Int, *b: Int):
    print(\"rest\")
def f(*a: String):
    print(\"texts\")
def main():
    f(1)
    f(1, 2)
    f(\"a\")
")
  ["one", "rest", "texts"]

#guard rejected (made ++ "def f(*a: Int):
    pass
def f(*a: String):
    pass
def main():
    f()
") "ambiguousCall"

#guard prints (made ++ "def f(*xs: Int) -> Int:
    if len(xs) == 0:
        return 0
    return xs[0] + f()
def main():
    print(f(4, 5))
")
  ["4"]

-- `*e` in a call beside a tuple that is unpacked into variables.
#guard rejected ("def f(a: Int):
    pass
def main():
    var x, y = (3, False)
    f(*0)
") "badUnpack"

end MojoGrimoireTest.Parse.Variadics
