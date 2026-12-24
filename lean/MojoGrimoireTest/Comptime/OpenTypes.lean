import MojoGrimoire.Driver.Main

/-!
Tests of types with open parameters, `P[3, _]`, `P[...]` and a bare `P`, and
of constants with parameters (#2052), from the probes of
`tests/sweep/open-types/`. Each verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.OpenTypes

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints, or the class of its error. -/
private def result (source : String) : Except String (List String) :=
  match parseSubset source with
  | .error (.rejected r) => .error (CheckError.className r.error)
  | .error (.syntax e) => .error ("syntax: " ++ e.message)
  | .error (.outside o) => .error ("outside: " ++ o.message)
  | .ok prog => match run prog 100000 with
    | .rejected r => .error (CheckError.className r.error)
    | .finished out => .ok out
    | _ => .error "stopped"

/-- The structs that most of the programs use. -/
private def structs : String := "@fieldwise_init
struct P[a: Int, b: Int](Copyable, Writable):
    var n: Int
@fieldwise_init
struct D[a: Int, b: Int = 7](Copyable, Writable):
    var n: Int
@fieldwise_init
struct Z[a: Int, b: Int = a + 1](Copyable, Writable):
    var n: Int
"

private def prints (source : String) (out : List String) : Bool :=
  (result (structs ++ source)).toOption == some out

private def rejected (source error : String) : Bool :=
  match result (structs ++ source) with
  | .error e => e == error
  | .ok _ => false

-- What the brackets bind.

#guard prints "comptime Q = P[3, _]
def main():
    print(Q[b=4](1))
"
  ["P[3 : SIMD[DType.int, 1], 4 : SIMD[DType.int, 1]](n=1)"]

#guard prints "comptime Q = P[b=_, a=_]
def main():
    print(Q[4, 5](1))
"
  ["P[4 : SIMD[DType.int, 1], 5 : SIMD[DType.int, 1]](n=1)"]

#guard prints "comptime Q = P[3, ...]
def main():
    print(Q[4](1))
"
  ["P[3 : SIMD[DType.int, 1], 4 : SIMD[DType.int, 1]](n=1)"]

#guard prints "comptime Q = P[_, ...]
def main():
    print(Q[4, 5](1))
"
  ["P[4 : SIMD[DType.int, 1], 5 : SIMD[DType.int, 1]](n=1)"]

#guard prints "comptime Q = Z[_]
def main():
    print(Q[4](1))
"
  ["Z[4 : SIMD[DType.int, 1], 5 : SIMD[DType.int, 1]](n=1)"]

#guard rejected "comptime Q = P[3]
def main():
    print(Q[4](1))
"
  "arityMismatch"

#guard rejected "comptime Q = P[3, _]
def main():
    print(Q[4, 5](1))
"
  "arityMismatch"

#guard rejected "comptime Q = P[_, c=3]
def main():
    print(1)
"
  "unexpectedKeyword"

#guard rejected "comptime Q = P[Int, _]
def main():
    print(1)
"
  "typeMismatch"

#guard prints "struct S[a: Int = 3]:
    def __init__(out self):
        pass
comptime Q = S[]
def main():
    print(Q().a)
"
  ["3"]

-- Names of open types.

#guard prints "comptime Q = P[_, _]
comptime R = Q[3, _]
comptime S = R[4]
def main():
    print(S(1))
"
  ["P[3 : SIMD[DType.int, 1], 4 : SIMD[DType.int, 1]](n=1)"]

#guard prints "comptime Q = P[3, _]
def f(x: P[3, 4]):
    print(x)
def main():
    f(Q[4](1))
"
  ["P[3 : SIMD[DType.int, 1], 4 : SIMD[DType.int, 1]](n=1)"]

#guard prints "comptime Q = D[3, _]
def main():
    print(Q[4](1))
"
  ["D[3 : SIMD[DType.int, 1], 4 : SIMD[DType.int, 1]](n=1)"]

#guard prints "comptime Q = P[3, _]
def main():
    print(Q.a)
"
  ["3"]

#guard prints "struct S[k: Int]:
    comptime m = 2
def main():
    print(S.m)
"
  ["2"]

#guard prints "struct S[k: Int]:
    comptime Q = P[Self.k, _]
def main():
    print(S[2].Q[4](1))
"
  ["P[2 : SIMD[DType.int, 1], 4 : SIMD[DType.int, 1]](n=1)"]

#guard prints "def main():
    comptime Q = P[3, _]
    print(Q[4](1))
"
  ["P[3 : SIMD[DType.int, 1], 4 : SIMD[DType.int, 1]](n=1)"]

#guard prints "def f[a: Int = 9](x: P[a, 4]):
    print(a)
def main():
    f(P[3, 4](1))
"
  ["3"]

#guard prints "struct S[k: Int]:
    @staticmethod
    def g() -> Int:
        return Self.k
comptime Q = S
def main():
    print(Q[4].g())
"
  ["4"]

-- Constants with parameters.

#guard prints "comptime Q[a: Int, b: Int = 5] = P[a, b]
def main():
    print(Q[1](1))
    print(Q[1, 2](1))
"
  ["P[1 : SIMD[DType.int, 1], 5 : SIMD[DType.int, 1]](n=1)", "P[1 : SIMD[DType.int, 1], 2 : SIMD[DType.int, 1]](n=1)"]

#guard prints "comptime Q[a: Int, b: Int] = P[b, a]
comptime R = Q[1, _]
def main():
    print(R[2](1))
"
  ["P[2 : SIMD[DType.int, 1], 1 : SIMD[DType.int, 1]](n=1)"]

#guard prints "comptime Q[a: Int] = P[a, _]
def main():
    print(Q[1][2](1))
"
  ["P[1 : SIMD[DType.int, 1], 2 : SIMD[DType.int, 1]](n=1)"]

#guard prints "comptime A1[n: Int] where n > 0 = n + 1
def main():
    print(A1[3])
"
  ["4"]

#guard prints "comptime Q[a: Int, b: Int] = P[b, a]
def main():
    print(Q[b=1, a=2](1))
"
  ["P[1 : SIMD[DType.int, 1], 2 : SIMD[DType.int, 1]](n=1)"]

#guard prints "comptime Q[*ns: Int] = len(ns)
def main():
    print(Q[1, 2, 3])
"
  ["3"]

#guard rejected "comptime A1[n: Int] = A1[n - 1]
def main():
    print(1)
"
  "recursiveStruct"

#guard rejected "comptime Q[a: Int] = a
comptime Q[a: Int, b: Int] = b
def main():
    print(Q[1])
"
  "duplicate"

#guard rejected "comptime A1[n: Int] = n + \"a\"
def main():
    print(1)
"
  "typeMismatch"

#guard rejected "comptime Q[a: Int, b: Int] = P[b, a]
def main():
    print(Q[1](1))
"
  "noMatchingInit"

-- Types of arguments.

#guard prints "def f(x: P):
    print(x, x.a, x.b)
def main():
    f(P[3, 4](1))
"
  ["P[3 : SIMD[DType.int, 1], 4 : SIMD[DType.int, 1]](n=1) 3 4"]

#guard prints "def f(x: P[3, _]):
    print(x.a, x.b)
def main():
    f(P[3, 4](1))
"
  ["3 4"]

#guard prints "comptime Q = P[3, _]
def f(x: Q):
    print(x)
def main():
    f(P[3, 4](1))
"
  ["P[3 : SIMD[DType.int, 1], 4 : SIMD[DType.int, 1]](n=1)"]

#guard prints "def f(x: P) -> P[x.b, x.a]:
    return P[x.b, x.a](x.n)
def main():
    print(f(P[3, 4](1)))
"
  ["P[4 : SIMD[DType.int, 1], 3 : SIMD[DType.int, 1]](n=1)"]

#guard prints "def f(x: P, y: P[x.b, _]):
    print(x, y)
def main():
    f(P[3, 4](1), P[4, 5](2))
"
  ["P[3 : SIMD[DType.int, 1], 4 : SIMD[DType.int, 1]](n=1) P[4 : SIMD[DType.int, 1], 5 : SIMD[DType.int, 1]](n=2)"]

#guard prints "def f(x: P):
    comptime if x.a == 3:
        print(\"three\")
    else:
        print(\"other\")
def main():
    f(P[3, 4](1))
    f(P[4, 4](1))
"
  ["three", "other"]

#guard rejected "def f(x: P):
    x.zz()
def main():
    pass
"
  "unknownAttribute"

#guard rejected "def g(x: P[_, 4]):
    print(\"g\", x)
def f(x: P):
    g(x)
def main():
    f(P[3, 4](1))
"
  "typeMismatch"

#guard prints "def f(x: Optional):
    print(Bool(x))
def main():
    f(3)
"
  ["True"]

#guard prints "def f(x: Scalar):
    print(x, x.dtype)
def main():
    f(Int8(3))
    f(3)
    f(2.5)
"
  ["3 int8", "3 int", "2.5 float64"]

#guard prints "def f(x: SIMD):
    print(x, x.dtype)
def main():
    f(3)
"
  ["3 int"]

#guard rejected "struct W[k: Int](Copyable):
    var n: Int
    @implicit
    def __init__(out self, n: Int):
        self.n = n
def f(x: W):
    print(x.n)
def main():
    f(7)
"
  "typeMismatch"

#guard prints "struct S:
    def __init__(out self):
        pass
    def m(self, x: P):
        print(x)
def main():
    S().m(P[3, 4](1))
"
  ["P[3 : SIMD[DType.int, 1], 4 : SIMD[DType.int, 1]](n=1)"]

#guard prints "struct S:
    @staticmethod
    def m(x: P):
        print(x)
def main():
    S.m(P[3, 4](1))
"
  ["P[3 : SIMD[DType.int, 1], 4 : SIMD[DType.int, 1]](n=1)"]

#guard prints "def f(mut x: P):
    x.n += 1
def main():
    var p = P[3, 4](1)
    f(p)
    print(p)
"
  ["P[3 : SIMD[DType.int, 1], 4 : SIMD[DType.int, 1]](n=2)"]

#guard prints "def f(*, x: P):
    print(x)
def main():
    f(x=P[3, 4](1))
"
  ["P[3 : SIMD[DType.int, 1], 4 : SIMD[DType.int, 1]](n=1)"]

#guard rejected "struct S[k: Int]:
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def m(self: S[3]) -> Int:
        return 33
def main():
    print(S[3](1).m())
"
  "invalidSelf"

#guard prints "def f(x: D):
    print(x)
def main():
    f(D[3, 4](1))
    f(D[3](1))
"
  ["D[3 : SIMD[DType.int, 1], 4 : SIMD[DType.int, 1]](n=1)", "D[3 : SIMD[DType.int, 1], 7 : SIMD[DType.int, 1]](n=1)"]

#guard rejected "def f(x: P):
    print(x)
def main():
    f[3, 4](P[3, 4](1))
"
  "arityMismatch"

-- Overloads.

#guard prints "def f(x: P):
    print(\"open\")
def f(x: P[3, 4]):
    print(\"exact\")
def main():
    f(P[3, 4](1))
    f(P[3, 5](1))
"
  ["exact", "open"]

#guard prints "def f(x: P):
    print(\"open\")
def f(x: P[3, _]):
    print(\"part\")
def main():
    f(P[3, 4](1))
    f(P[4, 5](1))
"
  ["part", "open"]

#guard prints "def f(x: P[3, _]):
    print(\"first\")
def f(x: P[_, 4]):
    print(\"second\")
def main():
    f(P[3, 5](1))
    f(P[2, 4](1))
"
  ["first", "second"]

#guard prints "def f[X: AnyType](x: X):
    print(\"any\")
def f(x: P):
    print(\"open\")
def main():
    f(P[3, 4](1))
    f(3)
"
  ["any", "any"]

#guard rejected "def f(x: P[_, _]):
    print(\"a\")
def f(x: P):
    print(\"b\")
def main():
    f(P[3, 4](1))
"
  "duplicate"

-- Inside other types.

#guard rejected "def f(x: List[P[3, _]]):
    print(len(x))
def main():
    var a = [P[3, 4](1)]
    f(a)
"
  "typeMismatch"

#guard prints "def f(x: List[P[...]]):
    print(len(x), x[0].b)
def main():
    var x: List[P[3, 4]] = [P[3, 4](1)]
    f(x)
"
  ["1 4"]

#guard rejected "def f(x: Optional[P]):
    print(x.value())
def main():
    f(Optional(P[3, 4](1)))
"
  "typeMismatch"

#guard prints "def f(x: Tuple[Int, P[_, 4]]):
    print(x[0])
def main():
    f((1, P[3, 4](1)))
"
  ["1"]

-- Parameters.

#guard prints "comptime A[v: P[...]] = v.a + v.n
def main():
    print(A[P[3, 4](1)])
"
  ["4"]

#guard prints "def f[dt: DType, //, v: Scalar[dt]]():
    print(v, dt.is_floating_point())
def main():
    f[Float64(2.2)]()
    f[Int8(2)]()
"
  ["2.2 True", "2 False"]

#guard prints "def f[dt: DType, //, v: Scalar[dt]]():
    print(v, dt)
def main():
    f[dt=DType.int8, 3]()
"
  ["3 int8"]

#guard rejected "def f[X: Writable, //]():
    print(1)
def main():
    f()
"
  "arityMismatch"

-- Variables and calls.

#guard prints "def main():
    var x: Optional = 3
    print(x.value())
"
  ["3"]

#guard prints "struct W[X: Copyable & Deinitable, n: Int = 5](Copyable):
    var v: Self.X
    @implicit
    def __init__(out self, v: Self.X):
        self.v = v.copy()
def main():
    var x: W[_, _] = 7
    print(x.v, x.n)
    var y: W[_] = 8
    print(y.v, y.n)
    var z: W = 9
    print(z.v, z.n)
"
  ["7 5", "8 5", "9 5"]

#guard prints "def main():
    var x: Array[_, 2] = [1, 2]
    print(x[0])
"
  ["1"]

#guard prints "def main():
    var x: SIMD = 3
    print(x)
"
  ["3"]

#guard rejected "def main():
    var x: P = P[3, 4](1)
    x = P[3, 5](1)
"
  "typeMismatch"

#guard prints "def main():
    var x = P[3, 4](1)
    ref y: P = x
    print(y)
"
  ["P[3 : SIMD[DType.int, 1], 4 : SIMD[DType.int, 1]](n=1)"]

#guard rejected "def main():
    var x: P[3, _]
    x = P[3, 4](1)
    print(x)
"
  "invalidType"

#guard rejected "def main():
    print(len(List[P]()))
"
  "typeMismatch"

#guard rejected "struct S:
    var p: P
def main():
    pass
"
  "invalidType"

#guard rejected "def f() -> P:
    return P[3, 4](1)
def main():
    print(f())
"
  "invalidType"

#guard prints "def f(x: Scalar):
    print(x.dtype, x)
def main():
    f([4])
    f([2.5])
"
  ["int 4", "float64 2.5"]

-- A default value that names an open parameter, in the type of a variable.

#guard prints "def main():
    var x: Z[_] = Z[3, 9](1)
    print(x.a, x.b)
"
  ["3 9"]

#guard rejected "def main():
    var x: Z[3] = Z[3, 9](1)
    print(x.a, x.b)
"
  "typeMismatch"

#guard rejected "def main():
    var x: D[_] = D[3, 9](1)
    print(x.a, x.b)
"
  "typeMismatch"

-- A constant that leaves a type of the library open, in the type of an argument.

#guard prints "comptime V4 = SIMD[_, 4]
comptime A2 = Array[_, 2]
def f[dt: DType](x: V4[dt]) -> Scalar[dt]:
    return x[0] + x[3]
def g[T: Copyable & Deinitable](x: A2[T]) -> Int:
    return len(x)
def main():
    print(f(SIMD[DType.int8, 4](1, 2, 3, 4)))
    print(g([1, 2]))
"
  ["5", "2"]

-- Functions inside functions, and constants of a block.

#guard prints "def main():
    comptime Q = P[3, _]
    var y: Q = P[3, 5](2)
    var k = 10
    def f(x: Q) -> Int:
        return x.b
    def g[n: Int](x: P[n, _], y: P[_, n]) {imm} -> Int:
        return x.b + y.a + k
    print(f(y), g(P[4, 5](2), P[7, 4](1)))
"
  ["5 22"]

#guard rejected "def main():
    def f(x: P[3, _]) -> Int:
        return x.b
    print(f(P[4, 5](2)))
"
  "typeMismatch"

#guard rejected "def main():
    def f(x: P) -> Int:
        return x.b
    def f(y: P) -> Int:
        return y.a
    print(f(P[4, 5](2)))
"
  "duplicate"

-- Generic types of the library.

#guard prints "from std.collections import Deque
from std.utils import StaticTuple
def f(d: Deque) -> Int:
    return len(d)
def g(x: StaticTuple[_, 3]) -> Int:
    return x.size
def main():
    var d: Deque[_] = [1, 2]
    print(f(d), f([True]), g(StaticTuple[Int, 3](1, 2, 3)))
"
  ["2 1 3"]

#guard prints "from std.collections import Set
def f(x: Set) -> Int:
    return 1
def f(x: Set[_]) -> Int:
    return 2
def f(x: Optional) -> Int:
    return 3
def main():
    print(f(Set[Int](1)), f(Optional[Int](1)))
"
  ["2 3"]

#guard prints "def f(x: Array[T=Int, ...]) -> Int:
    return len(x)
def main():
    var x: Array[length=2, T=Int] = [1, 2]
    print(f(x))
"
  ["2"]

#guard rejected "def f(x: List) -> Int:
    return 1
def f(x: List[_]) -> Int:
    return 2
def main():
    print(0)
"
  "duplicate"

#guard rejected "def f(d: Deque) -> Int:
    return 1
def main():
    print(0)
"
  "unknownVariable"

#guard prints "struct W[a: Int, b: Int](Movable):
    def __init__(out self):
        pass
    def big(self) -> Int where Self.b > 2:
        return Self.b
def f(x: W[_, 3]):
    print(x.big(), reflect[type_of(x)].base_name())
def main():
    f(W[1, 3]())
    print(reflect[P[3, _][4]].base_name())
"
  ["3 W", "P"]

#guard rejected "def main():
    print(reflect[P[3, _]].base_name())
"
  "typeMismatch"

#guard prints "struct V[a: Int, b: Int = 2](Copyable, Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __add__[c: Int](self, o: V[Self.a, c]) -> V[Self.a, Self.b + c]:
        return V[Self.a, Self.b + c](self.n + o.n)
    def __call__(self, xs: List, o: V) -> Int:
        return len(xs) * 100 + o.a * 10 + self.n
def f(x: V, y: V[x.a, _]) -> Int:
    var z = x + y
    return z.b * 100 + z.n
def main():
    print(f(V[3, 4](1), V[3, 5](2)), V[1](2)([1, 2, 3], V[4](5)))
"
  ["903 342"]

#guard rejected "struct F[a: Int](Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __getitem__(self, o: F) -> Int:
        return o.a
def main():
    print(F[1](2)[3])
"
  "typeMismatch"

#guard rejected "struct F(Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __setitem__(mut self, o: List, v: Int):
        self.n = len(o)
def main():
    var w = F(3)
    w[2] = 20
"
  "missingMethod"

end MojoGrimoireTest.Comptime.OpenTypes
