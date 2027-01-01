import MojoGrimoire.Driver.Main
import MojoGrimoireTest.SourceText

/-!
Tests of what traits ask for and give (#2057): associated types and constants,
default methods, traits that build on traits, and methods with type
parameters. The rules are checked by the probes of
`tests/sweep/associated-types/`, `tests/sweep/trait-inheritance/` and
`tests/sweep/generic-methods/`; this is one test of each part of them. Each
verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.Traits

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver
open MojoGrimoireTest.SourceText.InDeclaration

-- Each struct says which type its trait's member is.
#guard prints "trait N:
    comptime E: Copyable & Deinitable
    def get(self) -> Self.E:
        ...
@fieldwise_init
struct I(N):
    comptime E = Int
    var n: Int
    def get(self) -> Int:
        return self.n
@fieldwise_init
struct S(N):
    comptime E = String
    var s: String
    def get(self) -> String:
        return self.s
def g[X: N](x: X) -> X.E:
    return x.get()
def main():
    print(g(I(4)), g(S(\"a\")))
"
  ["4 a"]

-- Generic code knows only the bound of the member.
#guard rejected "trait N:
    comptime E: Copyable & Deinitable
    def get(self) -> Self.E:
        ...
@fieldwise_init
struct I(N):
    comptime E = Int
    var n: Int
    def get(self) -> Int:
        return self.n
def g[X: N](x: X):
    print(x.get())
def main():
    g(I(4))
"
  "notPrintable" "g"

-- A struct without the member lacks a part of the trait.
#guard rejected "trait N:
    comptime E: Copyable & Deinitable
    def get(self) -> Self.E:
        ...
@fieldwise_init
struct I(N):
    comptime E = Int
    var n: Int
    def get(self) -> Int:
        return self.n
@fieldwise_init
struct A(N):
    var n: Int
    def get(self) -> Int:
        return self.n
def main():
    print(1)
"
  "traitConformance" "A"

-- A member that the trait fixes is known in generic code.
#guard prints "trait D:
    comptime E = Int
struct A(D):
    pass
def g[X: D](a: X.E) -> Int:
    return a + 1
def main():
    print(g[A](3))
"
  ["4"]

-- Two defaults for one constant.
#guard rejected "trait P:
    comptime k: Int = 4
trait Q:
    comptime k: Int = 5
struct A(P, Q):
    pass
def main():
    print(1)
"
  "traitConformance" "A"

-- One constant with two types, in one type parameter.
#guard rejected "trait P:
    comptime k: Int
trait Q:
    comptime k = 5
def g[X: P & Q](x: X):
    pass
def main():
    print(1)
"
  "duplicate" "g"

-- Any other error comes first.
#guard rejected "trait P:
    comptime k: Int
trait Q:
    comptime k = 5
def g[X: P & Q](x: X):
    pass
def f():
    var x: Int = \"a\"
def main():
    print(1)
"
  "typeMismatch" "f"

-- A default calls the struct's own methods, or other defaults.
#guard prints "trait P:
    @staticmethod
    def k(n: Int) -> Int:
        return n * 2
    def h(self) -> Int:
        return 1
    def f(self) -> Int:
        return Self.k(3) + self.h()
@fieldwise_init
struct A(P):
    def h(self) -> Int:
        return 10
def main():
    print(A().f())
"
  ["16"]

-- The body of a default knows no field.
#guard rejected "trait P:
    def f(self) -> Int:
        return self.n
@fieldwise_init
struct A(P):
    var n: Int
def main():
    print(1)
"
  "unknownAttribute" "P_f$of0"

-- A default stands beside a method with other arguments.
#guard prints "trait P:
    def f(self, n: Int) -> Int:
        return n
@fieldwise_init
struct A(P):
    def f(self, s: String) -> Int:
        return 1
def main():
    print(A().f(5), A().f(\"a\"))
"
  ["5 1"]

-- One default that comes by two ways is one.
#guard prints "trait P:
    def f(self) -> Int:
        return 1
trait Q(P):
    pass
trait R(P):
    pass
@fieldwise_init
struct A(Q, R):
    pass
def main():
    print(A().f())
"
  ["1"]

-- Two defaults for one method.
#guard rejected "trait P:
    def f(self) -> Int:
        return 1
trait Q:
    def f(self) -> Int:
        return 2
@fieldwise_init
struct A(P, Q):
    pass
def main():
    print(1)
"
  "traitConformance" "A"

-- Two traits ask for one method with two results.
#guard rejected "trait P:
    def f(self) -> Int:
        ...
trait Q:
    def f(self) -> Bool:
        ...
def g[X: P & Q](x: X) -> Int:
    return x.f()
def main():
    print(1)
"
  "ambiguousCall" "g"

-- A trait may ask for a method with type parameters.
#guard prints "trait P:
    def m[U: AnyType](self, u: U) -> Int:
        ...
@fieldwise_init
struct A(P):
    def m[V: AnyType](self, u: V) -> Int:
        comptime if conforms_to(V, Writable):
            return 2
        else:
            return 3
struct U:
    def __init__(out self):
        pass
def g[X: P](x: X) -> Int:
    return x.m(3) * 10 + x.m(U())
def main():
    print(g(A()))
"
  ["23"]

-- Its parameter must have the bound that the trait writes.
#guard rejected "trait P:
    def m[U: AnyType](self, u: U) -> Int:
        ...
@fieldwise_init
struct A(P):
    def m[U: Copyable](self, u: U) -> Int:
        return 1
def main():
    print(1)
"
  "traitConformance" "A"

-- A default with a type parameter.
#guard prints "trait P:
    def m[U: Writable](self, u: U):
        print(\"d\", u)
@fieldwise_init
struct A(P):
    pass
def g[X: P](x: X):
    x.m(3)
    x.m(\"s\")
def main():
    g(A())
"
  ["d 3", "d s"]

-- An initializer with a type parameter beside one without.
#guard prints "struct A:
    var n: Int
    def __init__[W: Writable](out self, w: W):
        print(\"gen\", w)
        self.n = 1
    def __init__(out self, n: Int):
        self.n = n
def main():
    print(A(\"s\").n, A(7).n)
"
  ["gen s", "1 7"]

/-- A trait that fixes `E`, a struct of it, and `g` with the body `body`. -/
private def fixes (params body : String) : String :=
  s!"trait D:
    comptime E = Int
@fieldwise_init
struct A(D):
    pass
def g[X: D]({params}) -> Int:
{body}
def main():
    print(1)
"

-- A value of the type that a trait fixes converts, and a literal does not.
#guard prints (fixes "n: Int" "    var a: X.E = n\n    a += 3\n    return a") ["1"]
#guard rejected (fixes "n: Int" "    var a: X.E = 3\n    return a") "typeMismatch" "g"
#guard rejected (fixes "n: Int" "    var a: X.E = 3 + 4\n    return a") "typeMismatch" "g"
#guard rejected (fixes "n: Int" "    return X.E(n)") "noMatchingInit" "g"

-- Of the elements of `List[X.E]` nothing is known.
#guard prints (fixes "a: List[X.E]" "    return a[0] + len(a)") ["1"]
#guard rejected (fixes "mut a: List[X.E]" "    return a.pop()") "unprovenConstraint" "g"
#guard rejected (fixes "n: Int" "    var a = List[X.E]()\n    a.append(n)\n    return a[0]") "unprovenConstraint" "g"

/-- A trait of the program with the default method `m` beside the library's
trait `k`, and a struct that takes it. -/
private def beside (k m rest : String) : String :=
  s!"trait P({k}):
    def {m}:
        return True
@fieldwise_init
struct A(P):
    var n: Int
{rest}
def main():
    print(A(1).n)
"

-- The library's `Comparable` has a default for `__le__` and none for `__lt__`.
#guard rejected (beside "Comparable" "__le__(self, other: Self) -> Bool"
  "    def __lt__(self, other: Self) -> Bool:\n        return self.n < other.n") "traitConformance" "A"
#guard prints (beside "Comparable" "__lt__(self, other: Self) -> Bool" "") ["1"]

-- What `Comparable` gives comes also through a trait of the program.
#guard prints "trait P(Comparable):
    pass
@fieldwise_init
struct A(P):
    var n: Int
    def __lt__(self, other: Self) -> Bool:
        return self.n < other.n
def main():
    print(A(1) == A(1), A(2) != A(2), A(1) >= A(2))
"
  ["True False False"]

-- A default value in brackets is the trait's in generic code, the struct's else.
#guard prints "trait P:
    def m[n: Int = 2](self) -> Int:
        ...
@fieldwise_init
struct A(P):
    def m[k: Int = 5](self) -> Int:
        return k
def g[X: P](x: X) -> Int:
    return x.m()
def main():
    print(g(A()), A().m())
"
  ["2 5"]

-- `&` combines traits only.
#guard rejected "trait P:
    pass
def g[X: P & Int](x: X):
    pass
def main():
    print(1)
"
  "missingMethod" "checks__v3"

-- A parameter is inferred through a member that names it.
#guard prints "struct S[Z: Copyable & Deinitable]:
    comptime E = Self.Z
    var v: Self.E
    def __init__(out self, var v: Self.E):
        self.v = v^
def main():
    print(S(3).v)
"
  ["3"]

-- A list of a member that a trait fixes must be given away, and nothing compares it.
#guard rejected "trait D:
    comptime E = Int
def g[X: D](var a: List[X.E]):
    pass
def main():
    print(1)
"
  "missingExplicitDestruction" "g"
#guard rejected "trait D:
    comptime E = Int
def g[X: D](a: List[X.E], b: List[X.E]) -> Bool:
    return a == b
def main():
    print(1)
"
  "unprovenConstraint" "g"

-- A trait may ask for several methods of one name, one of them with `Self` or any number of arguments, and a
-- constant is made by the same method as at run time (`o_pack_beside_self`, `q_pack_constant`, `q_two_plain`).
private def merging (main : String) : String := "trait Merge:
    def add(self, other: Self) -> Int: ...
    def add(self, *n: Int) -> Int: ...
@fieldwise_init
struct Sum(Merge, Copyable):
    var t: Int
    def add(self, *n: Int) -> Int: return len(n)
    def add(self, other: Self) -> Int: return other.t * 10
def fill[W: Merge](w: W, o: W) -> Int: return w.add(o) * 100 + w.add(5, 6, 7)
" ++ main

#guard prints (merging "def main(): print(fill(Sum(1), Sum(2)))\n") ["2003"]
#guard prints (merging "comptime N = fill(Sum(1), Sum(2))\ndef main(): print(N)\n") ["2003"]
#guard prints "trait Merge:
    def add(self, n: Int) -> Int: ...
    def add(self, s: String) -> Int: ...
@fieldwise_init
struct Sum(Merge, Copyable):
    var t: Int
    def add(self, s: String) -> Int: return 3
    def add(self, n: Int) -> Int: return 20
def fill[W: Merge](w: W) -> Int: return w.add(5) + w.add(\"s\") * 100
def main(): print(fill(Sum(1)))
"
  ["320"]

end MojoGrimoireTest.Comptime.Traits
