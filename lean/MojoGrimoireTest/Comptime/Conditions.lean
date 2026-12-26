import MojoGrimoire.Driver.Main

/-!
Tests of the methods and the conformances that exist only where a condition
holds (#1945). The rule is checked by the probes of
`tests/sweep/conditional-conformance/` and by random programs; this is one test
of each part of it. Each verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.Conditions

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints, or the class of its error. -/
private def result (source : String) : Except String (List String) :=
  match parseSubset source with
  | .error (.rejected r) => .error (CheckError.className r.error)
  | .error (.syntax e) => .error e.message
  | .error (.outside o) => .error o.message
  | .ok prog => match run prog 100000 with
    | .rejected r => .error (CheckError.className r.error)
    | .finished out => .ok out
    | _ => .error "stopped"

/-- A trait `K`, a struct `A` that has it and a struct `N` that does not. -/
private def names : String := "trait K:
    def f(self) -> Int: ...
@fieldwise_init
struct A(K, Copyable):
    var n: Int
    def f(self) -> Int: return self.n
@fieldwise_init
struct N(Copyable):
    var n: Int
def g[Y: K](y: Y) -> Int: return y.f()
"

private def prints (source : String) (out : List String) : Bool := (result (names ++ source)).toOption == some out

private def fails (source error : String) : Bool :=
  match result (names ++ source) with
  | .error e => e == error
  | .ok _ => false

/-- A box of an `X` that is a `K` when `X` is one, and whose method has the
condition `c`, followed by the program `rest`. -/
private def box (c rest : String) : String := "@fieldwise_init
struct B[X: Copyable & Deinitable](K where conforms_to(X, K)):
    var a: Self.X
    def f(self) -> Int" ++ c ++ ": return 5
" ++ rest

#guard prints (box "" "def main(): print(g(B(A(1))), B(N(2)).f())\n") ["5 5"]
#guard fails (box "" "def main(): print(g(B(N(1))))\n") "typeMismatch"
#guard fails (box " where conforms_to(Self.X, K)" "def main(): print(B(N(1)).f())\n") "violatedConstraint"

-- The method must be there wherever the trait is.
#guard fails (box " where conforms_to(Self.X, Writable)" "def main(): print(1)\n") "traitConformance"

-- In generic code the struct has the trait where its condition is proved.
#guard prints (box "" "def h[Z: Copyable & Deinitable](b: B[Z]) -> Int where conforms_to(Z, K): return g(b)
def main(): print(h(B(A(1))))
") ["5"]
#guard fails (box "" "def h[Z: Copyable & Deinitable](b: B[Z]) -> Int: return g(b)
def main(): print(1)
") "typeMismatch"

/-- Two methods that differ in their conditions alone, `c` and `d`. -/
private def either (c d rest : String) : String := "@fieldwise_init
struct B[X: Copyable & Deinitable]:
    var a: Self.X
    def m(self) -> Int where " ++ c ++ ": return 1
    def m(self) -> Int where " ++ d ++ ": return 2
" ++ rest

#guard prints (either "conforms_to(Self.X, K)" "not conforms_to(Self.X, K)"
  "def main(): print(B(A(1)).m(), B(N(1)).m())\n") ["1 2"]
#guard fails (either "conforms_to(Self.X, K)" "conforms_to(Self.X, Copyable)"
  "def main(): print(B(A(1)).m())\n") "ambiguousCall"

-- A copy under a condition: the fields must be copyable there.
#guard prints "@fieldwise_init
struct B[X: Movable & Deinitable](Copyable where conforms_to(X, Copyable)):
    var a: Self.X
def main():
    var b = B(3)
    var c = b.copy()
    print(c.a)
" ["3"]
#guard fails "@fieldwise_init
struct B[X: Movable & Deinitable](Copyable where conforms_to(X, K)):
    var a: Self.X
def main(): print(1)
" "uncopyableField"

-- `B(copy=b)` under the condition of the copy, and in generic code.
#guard prints "@fieldwise_init
struct B[X: Movable & Deinitable](Copyable where conforms_to(X, Copyable)):
    var a: Self.X
def main():
    var b = B(1)
    var c = B(copy=b)
    print(c.a)
" ["1"]
#guard fails "@fieldwise_init
struct B[X: Movable & Deinitable](Copyable where conforms_to(X, Copyable)):
    var a: Self.X
def f[Z: Movable & Deinitable](b: B[Z]) -> B[Z]: return B(copy=b)
def main(): print(f(B(1)).a)
" "unprovenConstraint"

-- What a claim gives a type parameter: methods, static ones and initializers.
#guard prints "trait Mk:
    @staticmethod
    def make() -> Self: ...
    def __init__(out self, n: Int): ...
    def get(self) -> Int: ...
@fieldwise_init
struct M(Mk, Movable):
    var n: Int
    @staticmethod
    def make() -> Self: return Self(9)
    def get(self) -> Int: return self.n
def h[Z: Movable & Deinitable]() -> Int where conforms_to(Z, Mk):
    var a = Z.make()
    var b = Z(4)
    return a.get() * 10 + b.get()
def main(): print(h[M]())
" ["94"]

-- What a claim gives ends with it, for a type parameter and for a struct.
#guard fails (box "" "def h[Z: Copyable & Deinitable](b: B[Z]):
    comptime if conforms_to(Z, K): print(g(b))
    print(g(b))
def main(): print(1)
") "typeMismatch"
#guard fails "def h[Z: Movable & Deinitable](z: Z):
    comptime if conforms_to(Z, Copyable): var a = z.copy()
    else: var b = z.copy()
def main(): h(1)
" "notCopyable"
#guard prints "def h[Z: Movable & Deinitable](z: Z):
    comptime assert conforms_to(Z, Copyable)
    var a = z.copy()
def main():
    h(1)
    print(2)
" ["2"]

/-- A struct that cannot be copied and a box that can when its value can, with a
function on both whose body is `body`. -/
private def never (body : String) : String := "struct M(Movable):
    var n: Int
    def __init__(out self, n: Int): self.n = n
@fieldwise_init
struct B[X: Movable & Deinitable](Copyable where conforms_to(X, Copyable)):
    var a: Self.X
def h(m: M, b: B[M], xs: List[M]):
    " ++ body ++ "
def main():
    h(M(1), B(M(2)), List[M]())
    print(3)
"

-- All conditions hold in a branch that never runs, and only there.
#guard prints (never "comptime if conforms_to(M, Copyable): var c = b.copy()") ["3"]
#guard prints (never "comptime if 1 > 2: var c = xs.copy()") ["3"]
#guard fails (never "comptime if conforms_to(M, Copyable): var c = m.copy()") "notCopyable"
#guard fails (never "comptime if conforms_to(M, Copyable): print(1)
    var c = b.copy()") "violatedConstraint"

-- `not K` is `K where False`.
#guard fails "struct B(not Movable):
    var a: Int
    def __init__(out self): self.a = 1
def main():
    var b = B()
    var c = b^
" "notMovable"

-- A trait and its parent under conditions that do not agree.
#guard fails "trait L(K): pass
@fieldwise_init
struct B[n: Int](K where n > 0, L where n > 1):
    var a: Int
    def f(self) -> Int: return 1
def main(): print(1)
" "traitConformance"

-- The head of a struct is printed as it is written.
#guard ((parseRaw "struct B[n: Int](Copyable, K where n > 0):\n    pass\n").toOption.map (·.print)) ==
  some "struct B[n: Int](Copyable, K where n > 0):\n    pass\n"

end MojoGrimoireTest.Comptime.Conditions
