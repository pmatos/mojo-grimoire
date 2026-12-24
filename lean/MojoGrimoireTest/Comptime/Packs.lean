import MojoGrimoire.Driver.Main

/-!
Tests of parameters whose arguments have a type each, `[*Ts: Trait](*a: *Ts)`, and
of values in brackets, `[*ns: Int]` (#1917). The rule is checked by the probes of
`tests/sweep/variadics/`; this is one test of each part of it. Each verdict is
the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.Packs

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

-- The arguments have a type each. An index known at compile time tells which one it is.
#guard prints "def f[*Ts: Writable](*a: *Ts):
    print(len(a))
    comptime for i in range(a.__len__()):
        print(a[i])
def main():
    f()
    f(1)
    f(1, \"x\", 2.5)
" ["0", "1", "1", "3", "1", "x", "2.5"]

-- Parameters may stand before and after `*a`.
#guard prints "def f[*Ts: Writable](n: Int, *a: *Ts, k: Int = 4):
    print(n, *a, k)
def main():
    f(1, \"x\", True)
    f(1, k=2)
" ["1 x True 4", "1 2"]

-- `Ts` has the length of `a`.
#guard prints "def f[*Ts: Writable](x: Int, *a: *Ts):
    print(\"f\", x, len(Ts))
    comptime for i in range(1, len(Ts)):
        print(a[i])
def main():
    f(3, \"x\", 2.5)
    f(3)
" ["f 3 2", "2.5", "f 3 0"]

-- A method, and `*a` in the arguments of another call.
#guard prints "struct P:
    def __init__(out self): pass
    def show[*Ts: Writable](self, *a: *Ts):
        print(*a)
    def twice[*Ts: Writable](self, *a: *Ts):
        self.show(*a)
        self.show(0, *a)
def main():
    P().twice(1, \"x\")
" ["1 x", "0 1 x"]

-- An initializer of a struct that has the types in brackets.
#guard prints "struct S[*Ts: Writable & Movable]:
    var n: Int
    def __init__(out self, *a: *Self.Ts):
        self.n = len(a)
        print(*a)
def main():
    var s = S(3, \"x\")
    print(s.n)
" ["3 x", "2"]

-- `*Ts` in brackets passes the types on.
#guard prints "def g[*Ts: Writable](*a: *Ts):
    print(\"g\", *a)
def f[*Ts: Writable](*a: *Ts):
    g[*Ts](*a)
def main():
    f(1, \"x\")
" ["g 1 x"]

-- It must be all that the parameter takes.
#guard rejected "def g[*ns: Int]():
    print(\"g\", len(ns))
def f[*ns: Int]():
    g[*ns, 5]()
def main():
    f[1, 2]()
" "badUnpack"

-- The brackets may give the types, and the arguments convert.
#guard prints "def g[*Ts: Writable](*a: *Ts):
    print(\"g\", *a)
def main():
    g[Int, String](3, \"x\")
    g[Float64](3)
" ["g 3 x", "g 3.0"]

-- A method of the bound.
#guard prints "trait Shape:
    def area(self) -> Int: ...
struct A(Shape):
    def __init__(out self): pass
    def area(self) -> Int:
        return 1
struct B(Shape):
    def __init__(out self): pass
    def area(self) -> Int:
        return 2
def total[*Ts: Shape](*s: *Ts) -> Int:
    var t = 0
    comptime for i in range(len(Ts)):
        t += s[i].area()
    return t
def main():
    print(total(A(), B(), A()))
" ["4"]

-- `print` and its keywords.
#guard prints "def f[*Ts: Writable](*a: *Ts, sep: String = \"-\"):
    print(*a, sep=sep)
def main():
    f(1, \"x\")
    f(1, \"x\", sep=\"+\")
" ["1-x", "1+x"]

-- All of them as one text.
#guard prints "def f[*Ts: Writable](*a: *Ts):
    print(a)
    print(repr(a))
    print(String(a))
    print(\"x\", a, sep=\"-\")
def main():
    f(1, \"x\", 2.5)
" ["(1, x, 2.5)", "VariadicPack[SIMD[DType.int, 1], String, SIMD[DType.float64, 1]](Int(1), 'x', Float64(2.5))", "(1, x, 2.5)", "x-(1, x, 2.5)"]

-- The arguments for a `var *a` die together, once a use of all of them has run.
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
def g(x: T):
    print(\"g\")
def f(var *a: T):
    g(a[0])
    print(\"z\")
def main():
    f(T(1), T(2))
" ["new 1", "new 2", "g", "del 2", "del 1", "z"]

-- They are copied before the other arguments, and when nothing uses them, they die first.
#guard prints "struct IC(ImplicitlyCopyable, Writable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
        print(\"new\", n)
    def __init__(out self, *, copy: Self):
        self.n = copy.n + 100
        print(\"copy\", copy.n)
    def __del__(deinit self):
        print(\"del\", self.n)
def f[*Ts: Writable](var n: IC, var *a: *Ts):
    print(\"in\")
def main():
    var x = IC(1)
    var y = IC(2)
    var z = IC(3)
    f(x, y, z)
    print(x, y, z)
" ["new 1", "new 2", "new 3", "copy 2", "copy 3", "copy 1", "del 103", "del 102", "del 101", "in", "IC(n=1) IC(n=2) IC(n=3)", "del 3", "del 2", "del 1"]

-- They are destroyed whatever their type.
#guard prints "def g[*Ts: AnyType](var *a: *Ts):
    print(\"in\", len(a))
def main():
    g(1, \"x\")
" ["in 2"]

-- No function with fixed parameters takes `*a`.
#guard rejected "def rest[T: Writable, *Ts: Writable](a: T, *b: *Ts):
    print(a)
    comptime if len(Ts) > 0:
        rest(*b)
def main():
    rest(3, \"x\", 2.5)
" "badUnpack"

-- The types must have the bound of the other function.
#guard rejected "def g[*Ts: Copyable](*x: *Ts):
    print(x.__len__())
def f[*Ts: Writable](*a: *Ts):
    g(*a)
def main():
    f(1, 2)
" "typeMismatch"

-- As many arguments as types.
#guard rejected "def f[*Ts: Writable](*a: *Ts):
    print(\"f\")
def main():
    f[Int, String, Int](1, \"x\")
" "arityMismatch"

-- An element has the type of its place, not the one of an argument.
#guard rejected "def f[*Ts: Writable](mut *a: *Ts):
    a[0] = 5
def main():
    var x = 1
    f(x)
" "typeMismatch"

-- Nothing can be assigned to all of them.
#guard rejected "def f[*Ts: Writable](*a: *Ts):
    print(a)
    a = 3
def main():
    f(1)
" "immutablePlace"

-- No index of the running program.
#guard rejected "def f[*Ts: Writable](*a: *Ts):
    for i in range(len(a)):
        print(a[i])
def main():
    f(1, \"x\")
" "valueAsType"

-- No value is made of all of them.
#guard rejected "def f[*Ts: Writable](*a: *Ts):
    var t = Tuple(*a)
def main():
    f(1)
" "noMatchingInit"

-- Values in brackets, with none too.
#guard prints "def f[*ns: Int]():
    print(len(ns), ns)
def main():
    f[]()
    f()
    f[3]()
    f[3, 4]()
" ["0 ()", "0 ()", "1 (3)", "2 (3, 4)"]

-- In a struct.
#guard prints "struct S[*ns: Int]:
    var a: Int
    def __init__(out self):
        self.a = 0
        comptime for i in range(len(Self.ns)):
            self.a += Self.ns[i]
def main():
    print(S[1, 2, 3]().a)
    print(S[]().a)
" ["6", "0"]

-- Their representation.
#guard prints "def f[*ns: Int](x: Int):
    print(repr(ns))
def main():
    f[1, 2](3)
" ["ParameterList[SIMD[DType.int, 1]]((Int(1), Int(2)))"]

-- A loop at compile time.
#guard prints "def f[*ns: Int]():
    comptime for n in ns:
        print(n)
def main():
    f[1, 2]()
" ["1", "2"]

-- `*ns` must be all that the parameter takes.
#guard rejected "def g[*ns: Int]():
    print(\"g\", len(ns))
def f[*ns: Int]():
    g[5, *ns]()
def main():
    f[1, 2]()
" "badUnpack"

-- Only a parameter of this kind can be passed on so.
#guard rejected "def g[*ns: Int]():
    print(\"g\", len(ns))
def main():
    comptime xs = [1, 2]
    g[*xs]()
" "typeMismatch"

-- Two `*` in one list, and `*Ts` where one argument stands.
#guard rejected "def f[*ns: Int, *Ts: Writable](): pass
def main(): pass
" "syntax: cannot have two '*' markers in the same parameter list"

#guard rejected "def f[*Ts: Writable](a: *Ts): pass
def main(): pass
" "syntax: variadic unpacking with '*' requires a variadic argument"

-- An element lives until the call that uses it has returned.
#guard prints "struct L(Movable, Writable):
    var n: Int
    def __init__(out self, n: Int): self.n = n
    def __deinit__(deinit self): print(\"del\", self.n)
def use(x: Some[Writable]): print(\"use\", x)
def f[*Ts: Writable](var *a: *Ts):
    use(a[0])
    print(\"end\")
def main(): f(L(1), L(2))
" ["use L(n=1)", "del 2", "del 1", "end"]

end MojoGrimoireTest.Comptime.Packs
