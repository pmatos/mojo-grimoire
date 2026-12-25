import MojoGrimoire.Driver.Main

/-!
Tests of the methods that a subscript, an attribute and the functions of rounding
run on a value of a type of the program (#2047), and of the defaults of traits that
stand beside a method of the struct (#2056). The rules are checked by the probes of
`tests/sweep/own-methods/` and `tests/sweep/writing/`; this is one test of each part of
them. Each verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.OwnParts

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints, or the class of its error and the
declaration that it is in. -/
private def result (source : String) : Except (String × String) (List String) :=
  let bad (r : Rejection) := .error (CheckError.className r.error, r.decl)
  match parseSubset source with
  | .error (.rejected r) => bad r
  | .error (.syntax e) => .error ("syntax", e.message)
  | .error (.outside o) => .error ("outside", o.message)
  | .ok prog => match run prog 100000 with
    | .rejected r => bad r
    | .finished out => .ok out
    | _ => .error ("stopped", "")

private def prints (source : String) (out : List String) : Bool := (result source).toOption == some out

private def rejected (source error decl : String) : Bool :=
  match result source with
  | .error e => e == (error, decl)
  | .ok _ => false

-- A value of a type that conforms to `Indexer` is an index, and the trait is needed.
#guard prints "@fieldwise_init
struct A(Indexer):
    var n: Int
    def __mlir_index__(self) -> __mlir_type.index:
        print(\"ix\", self.n)
        return self.n.__mlir_index__()
def main():
    var a = A(1)
    print(index(a))
    var xs = [10, 20, 30]
    print(xs[a])
    xs[a] = 7
    xs[a] += 1
    print(xs)
    var t = (1, 2)
    var s = \"abc\"
    print(s[byte=a])
"
  ["ix 1", "1", "ix 1", "ix 1", "20", "ix 1", "ix 1", "ix 1", "ix 1", "[10, 8, 30]", "ix 1", "b"]
#guard prints "@fieldwise_init
struct A(Indexer):
    var n: Int
    def __mlir_index__(self) -> __mlir_type.index:
        print(\"ix\", self.n)
        return self.n.__mlir_index__()
def main():
    for i in range(A(2)): print(i)
"
  ["ix 2", "0", "1"]
#guard rejected "@fieldwise_init
struct A:
    var n: Int
    def __mlir_index__(self) -> __mlir_type.index: return self.n.__mlir_index__()
def main():
    var xs = [1, 2, 3]
    print(xs[A(1)])
" "noMatchingMethod" "main"
#guard prints "struct V(Movable):
    var d: List[Int]
    def __init__(out self): self.d = [1, 2, 3]
    def __getitem__[I: Indexer](self, i: I) -> Int: return self.d[i]
def main():
    var v = V()
    print(v[1])
"
  ["2"]
#guard rejected "def f[I: Indexer](i: I) -> Int: return index(i) + 1
def main():
    print(f(2.5))
" "violatedConstraint" "index"

-- The functions of rounding ask for their traits.
#guard rejected "from std.math import Ceilable, ceil
@fieldwise_init
struct A:
    var n: Int
    def __ceil__(self) -> Self: return A(1)
def main():
    print(ceil(A(9)).n)
" "typeMismatch" "main"
#guard rejected "from std.math import Ceilable, ceil
@fieldwise_init
struct A(Ceilable):
    var n: Int
def main():
    print(3)
" "traitConformance" "A"
#guard prints "from std.math import Ceilable, ceil
def up[T: Ceilable](x: T) -> T: return ceil(x)
@fieldwise_init
struct A(Ceilable):
    var n: Int
    def __ceil__(self) -> Self: return A(self.n + 1)
def main():
    print(up(2.5), up(3), up(A(4)).n)
"
  ["3.0 3 5"]
#guard prints "@fieldwise_init
struct A(Roundable):
    var n: Int
    def __round__(self) -> Self: return A(-self.n)
    def __round__(self, k: Int) -> Self: return A(k)
def r[T: Roundable](x: T) -> T: return round(x, 2)
def main():
    print(r(A(1)).n, r(2.345))
"
  ["2 2.35"]
#guard prints "from std.math import CeilDivable, ceildiv
@fieldwise_init
struct A(CeilDivable):
    var n: Int
    def __ceildiv__(self, o: Self) -> Self: return A(self.n + o.n)
def main():
    print(ceildiv(A(1), A(2)).n)
"
  ["3"]

-- `op=` evaluates the indices once, and picks the getter and the setter by their own arguments.
#guard prints "@fieldwise_init
struct A(Movable):
    var n: Int
    def __getitem__(self) -> Int: return self.n
    def __setitem__(mut self, v: Int):
        print(\"set\", v)
        self.n = v
def main():
    var a = A(1)
    a[] += 5
    print(a[])
"
  ["set 6", "6"]
#guard prints "def ev(n: Int) -> Int:
    print(\"e\", n)
    return n
@fieldwise_init
struct G(Movable):
    var n: Int
    def __getitem__(self, i: Int) -> Int:
        print(\"g\", i)
        return 1
    def __getitem__(self, i: Int, j: Int) -> Int:
        print(\"g2\", i, j)
        return 2
    def __setitem__(mut self, i: Int, v: Int): print(\"s\", i, v)
    def __setitem__(mut self, i: Int, j: Int, v: Int): print(\"s2\", i, j, v)
def main():
    var g = G(1)
    g[ev(1)] += ev(2)
    g[ev(1), ev(3)] += ev(2)
    g[ev(1), ev(3)] = ev(2)
    print(g[1], g[1, 2])
"
  ["e 1", "e 2", "g 1", "s 1 3", "e 1", "e 3", "e 2", "g2 1 3", "s2 1 3 4", "e 1", "e 3", "e 2", "s2 1 3 2", "g 1", "g2 1 2", "1 2"]
#guard prints "@fieldwise_init
struct G(Movable):
    var n: Int
    def __getitem__(self, i: Int) -> Int: return 1
    def __setitem__(mut self, i: Int, v: Int): print(\"I\", i, v)
    def __setitem__(mut self, i: Int, v: String): print(\"S\", i, v)
def main():
    var g = G(1)
    g[1] += 2
    g[1] = 3
"
  ["I 1 3", "I 1 3"]
#guard rejected "@fieldwise_init
struct G(Movable):
    var n: Int
    def __getitem__(self, i: Int) -> Int: return 1
    def __setitem__(mut self, i: Int, v: Int): print(\"I\", i, v)
    def __setitem__(mut self, i: Int, v: String): print(\"S\", i, v)
def main():
    var g = G(1)
    g[1] = \"a\"
" "typeMismatch" "main"

-- The same with parameters in brackets.
#guard prints "struct V(Movable):
    var d: List[Int]
    def __init__(out self): self.d = [1, 2, 3]
    def __getitem__[I: Indexer](self, i: I) -> Int:
        print(\"get\", index(i))
        return self.d[index(i)]
    def __setitem__[I: Indexer](mut self, i: I, v: Int):
        print(\"set\", index(i), v)
        self.d[index(i)] = v
def k(n: Int) -> Int:
    print(\"k\", n)
    return n
def main():
    var v = V()
    v[k(1)] += k(7)
    v[UInt8(2)] *= 2
    print(v[1], v[UInt(2)], v[0])
"
  ["k 1", "k 7", "get 1", "set 1 9", "get 2", "set 2 6", "get 1", "get 2", "get 0", "9 6 1"]
#guard rejected "struct V(Movable):
    var d: List[Int]
    def __init__(out self): self.d = [1, 2, 3]
    def __getitem__[I: Indexer](self, i: I) -> Int: return self.d[index(i)]
def main():
    var v = V()
    v[1] += 7
" "immutablePlace" "main"
#guard prints "struct V(Movable):
    var d: List[Int]
    def __init__(out self): self.d = [1, 2, 3]
    def __getitem__[I: Indexer](ref self, i: I) -> ref [self.d[0]] Int:
        print(\"get\")
        return self.d[index(i)]
    def __setitem__[I: Indexer](mut self, i: I, v: Int):
        print(\"set\")
        self.d[index(i)] = v
def main():
    var v = V()
    v[1] = 7
    v[1] += 1
    print(v.d)
"
  ["set", "get", "[1, 8, 3]"]

-- An index or a name as a parameter, which must be known before the program runs.
#guard prints "@fieldwise_init
struct G(Movable):
    var n: Int
    def __getitem_param__[i: Int](self) -> Int: return i * 2
    def __getitem__(self, i: Int) -> Int: return i * 3
def main():
    var g = G(1)
    var k = 5
    print(g[4], g[k])
"
  ["8 15"]
#guard rejected "@fieldwise_init
struct G(Movable):
    var n: Int
    def __getitem_param__[i: Int](self) -> Int: return i * 2
def main():
    var g = G(1)
    var k = 3
    print(g[k])
" "valueAsType" "main"
#guard prints "@fieldwise_init
struct G(Movable):
    var n: Int
    var m: String
    def __getitem_param__[i: Int](ref self) -> ref [self.n] Int: return self.n
def main():
    var g = G(1, \"a\")
    g[4] = 5
    g[2] += 1
    print(g.n)
"
  ["6"]
#guard prints "@fieldwise_init
struct A(Movable):
    var n: Int
    def __getattr_param__[name: StaticString](self) -> Int:
        comptime if name == \"x\": return self.n
        else: return 0
def main():
    var a = A(4)
    print(a.x, a.y, a.n)
"
  ["4 0 4"]

-- A default stands beside a method that does not fit it, and a call through the trait takes it.
#guard prints "trait Sh:
    def f(mut self, n: Int) -> Int: return 1
struct A(Sh):
    def __init__(out self): pass
    def f(self, n: Int) -> Int: return 2
def g[X: Sh](mut x: X): print(x.f(0))
def main() raises:
    var a = A()
    print(a.f(1))
    g(a)
"
  ["2", "2"]
#guard prints "trait Sh:
    def f(self, n: Int) -> Int: return 1
struct A(Sh):
    def __init__(out self): pass
    def f(self, n: Int) -> String: return \"s\"
def g[X: Sh](x: X): print(x.f(0))
def main():
    g(A())
"
  ["1"]
#guard prints "trait Sh:
    def f(self, n: Int) -> Int: return 1
struct A(Sh):
    def __init__(out self): pass
    def f(mut self, n: Int) -> Int: return 2
def h(a: A): print(a.f(2))
def main():
    h(A())
"
  ["1"]
#guard prints "trait Pq:
    def f(self) -> Int: return 1
trait Qq:
    def f(self) -> Bool: return True
@fieldwise_init
struct A(Pq, Qq): pass
def g[X: Pq](x: X): print(x.f())
def h[X: Qq](x: X): print(x.f())
def main():
    g(A())
    h(A())
"
  ["1", "True"]
#guard prints "trait E(Equatable):
    def k(self): ...
@fieldwise_init
struct B(E):
    var n: Int
    def k(self): pass
def main(): print(B(1) == B(1), B(1) != B(1))
"
  ["True False"]
#guard prints "@fieldwise_init
struct A(Writable):
    var n: NoneType
def main(): print(A(None), repr(A(None)))
"
  ["A(n=None) A(n=None)"]

end MojoGrimoireTest.Comptime.OwnParts
