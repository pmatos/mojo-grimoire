import MojoGrimoire.Driver.Main

/-!
Tests of tuples of any types (#2052), of what a claim ends (#1945), and of `Iterator`,
defaults with another result and `index` in generic code (#2057), and of computed lengths
of arrays (#1814). The rules are checked by
the probes of `tests/sweep/`; this is one test of each part. Each verdict is the pinned
compiler's.
-/

namespace MojoGrimoireTest.Comptime.Bounds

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

-- `Tuple[*Ts]` tells the types of the elements, and `Tuple` is one of any types.
#guard prints "def f[*Ts: Writable & Movable](x: Tuple[*Ts]):
    comptime for i in range(len(Ts)):
        print(x[i])
def main():
    f((1, \"a\"))
" ["1", "a"]
#guard prints "def f(x: Tuple):
    print(len(x.Ts))
def main():
    f((1, \"a\"))
" ["2"]
#guard rejected "def f[*Ts: Movable](x: Tuple[*Ts]):
    print(len(x))
def main():
    f[Int, String]((1, 2))
" "typeMismatch"
#guard rejected "def f(x: Tuple) -> Int:
    return x[0]
def main():
    print(f((1, \"a\")))
" "typeMismatch"

-- `*Ts` is all that such a tuple holds, and no type is left open alone.
#guard rejected "def f[*Ts: Movable](x: Tuple[Int, *Ts]):
    print(x[0], len(Ts))
def main():
    f((1, \"a\"))
" "badUnpack"
#guard rejected "def f(x: Tuple[Int, _]):
    print(x[0])
def main():
    f((1, \"a\"))
" "arityMismatch"

-- A struct with values in brackets may leave them open.
#guard prints "struct S[a: Int, *ns: Int]:
    def __init__(out self): pass
def f(x: S):
    print(x.a, len(x.ns))
def main():
    f(S[7, 8, 9]())
" ["7 2"]
#guard prints "struct S[*ns: Int]:
    def __init__(out self): pass
def f[a: Int](x: S[a, 2]):
    print(len(x.ns), a)
def main():
    f(S[1, 2]())
" ["2 1"]

-- A claim does not end what was there before it; a `where` does.
#guard rejected "def h[Z: Movable](var z: Z):
    comptime if conforms_to(Z, Deinitable):
        print(\"ok\")
def main():
    print(1)
" "missingExplicitDestruction"
#guard rejected "def h[Z: Movable](var z: Z):
    comptime assert conforms_to(Z, Deinitable)
    print(\"ok\")
def main():
    print(1)
" "missingExplicitDestruction"
#guard prints "def h[Z: Movable & Defaultable]():
    comptime if conforms_to(Z, Deinitable):
        var z = Z()
        print(\"ok\")
def main():
    print(1)
" ["1"]
#guard prints "def h[Z: Movable](var z: Z) -> Z:
    comptime if conforms_to(Z, Deinitable):
        print(\"k\")
        return z^
    else:
        return z^
def main():
    print(1)
" ["1"]
#guard prints "def h[Z: Movable](var z: Z) where conforms_to(Z, Deinitable):
    print(\"ok\")
def main():
    print(1)
" ["1"]

-- Generic code over an `Iterator` calls `__next__` and does not loop.
#guard prints "def total[I: Iterator](var it: I) -> List[I.Element]:
    var r = List[I.Element]()
    while True:
        try:
            r.append(it.__next__())
        except StopIteration:
            break
    return r^
struct It(Iterator):
    comptime Element = Int
    var n: Int
    def __init__(out self): self.n = 0
    def __next__(mut self) raises StopIteration -> Int:
        if self.n == 3: raise StopIteration()
        self.n += 1
        return self.n
def main():
    print(total(It()))
" ["[1, 2, 3]"]
#guard rejected "def f[I: Iterator](var it: I) raises:
    _ = it.__next__()
def main():
    print(1)
" "missingExplicitDestruction"
#guard rejected "def first[I: Iterator](var it: I) where conforms_to(I.Element, Writable):
    for x in it: print(x)
def main():
    print(1)
" "missingMethod"
#guard rejected "struct A(Iterator):
    def __next__(mut self) raises StopIteration -> Int: return 1
def main():
    print(1)
" "traitConformance"

-- What a function gives tells the parameter that its type names.
#guard prints "trait P:
    comptime E: Copyable & Deinitable
    def get(self) -> Self.E: ...
@fieldwise_init
struct A(P):
    comptime E = Int
    def get(self) -> Int: return 4
def mp[X: P, U: Copyable & Deinitable, F: def(X.E) -> U](x: X, f: F) -> U:
    return f(x.get())
def sq(n: Int) -> String: return String(n * n) + \"!\"
def main(): print(mp(A(), sq))
" ["16!"]
#guard rejected "trait P:
    comptime E: Copyable & Deinitable
    def get(self) -> Self.E: ...
    def mp[U: Copyable & Deinitable, F: def(Self.E) -> U](self, f: F) -> U:
        return f(self.get())
@fieldwise_init
struct A(P):
    comptime E = Int
    def get(self) -> Int: return 4
def sq(n: String) -> Int: return 1
def main():
    print(A().mp(sq))
" "typeMismatch"

-- Two defaults that differ in the result alone cannot be told apart, but through a bound.
#guard rejected "trait P:
    def f(self) -> Int: return 1
trait Q:
    def f(self) -> Bool: return True
@fieldwise_init
struct A(P, Q): pass
def main():
    var x: Int = A().f()
    print(x)
" "ambiguousCall"
#guard prints "trait P:
    def f(self) -> Int: return 1
trait Q:
    def f(self) -> Bool: return True
@fieldwise_init
struct A(P, Q): pass
def g[X: P](x: X) -> Int: return x.f()
def main():
    print(g(A()))
" ["1"]

-- A default with a condition is one of the methods of its name.
#guard prints "trait K: pass
struct SK(K): pass
trait Q:
    def hh(self) -> Int: return 7
@fieldwise_init
struct B[X: AnyType](Q where conforms_to(X, K)):
    var a: Int
    def hh(self, z: Int) -> Int: return 1
def main(): print(B[SK](1).hh(), B[SK](1).hh(2))
" ["7 1"]
#guard rejected "trait K: pass
trait Q:
    def hh(self) -> Int: return 7
@fieldwise_init
struct B[X: AnyType](Q where conforms_to(X, K)):
    var a: Int
    def hh(self, z: Int) -> Int: return 1
def main(): print(B[Int](1).hh())
" "noMatchingMethod"

-- A list of a member that a trait fixes is kept by no variable.
#guard rejected "trait D:
    comptime E = Int
def g[X: D]() -> Int:
    var a = List[X.E]()
    return len(a)
def main():
    print(1)
" "missingExplicitDestruction"
#guard prints "trait D:
    comptime E = Int
def h[X: D](a: X.E): pass
def g[X: D]():
    h[X](3)
def main():
    print(1)
" ["1"]

-- `index` takes integers, and values of a parameter bounded by `Indexer`.
#guard prints "def f[I: Indexer](xs: List[Int], i: I) -> Int:
    return xs[i] + index(i)
def main():
    print(f([5, 6, 7], 2), f([5, 6, 7], UInt8(1)))
" ["9 7"]
#guard prints "def f[I: Indexer](xs: String, var ys: List[Int], i: I, r: Array[Int, 3]) -> Int:
    ys[i] = 4
    ys[i] += 1
    print(ys[i], r[i], xs[byte=i])
    ref z = ys[i]
    return z
def main():
    print(f(\"abc\", [5, 6, 7], 2, [1, 2, 3]))
" ["5 3 c", "5"]
#guard rejected "def main():
    print(index(2.5))
" "violatedConstraint"
#guard rejected "def main():
    print(index(True))
" "typeMismatch"

-- The length of an array may be computed.
#guard prints "def main():
    var b: Array[Int, 1 + 2] = [1, 2, 3]
    print(len(b))
" ["3"]
#guard prints "def main():
    var b: Array[Array[Int, 1 + 1], 2 - 1] = [[1, 2]]
    print(b[0][1])
" ["2"]
#guard rejected "def main():
    var b: Array[Int, 1 + 2] = [1, 2]
    print(len(b))
" "noMatchingInit"
#guard rejected "def main():
    var n = 3
    var b: Array[Int, n + 1] = [1, 2, 3]
    print(len(b))
" "valueAsType"

-- In it, the call of an evaluated function is its body; that of another one is not.
#guard rejected "@always_inline(\"builtin\")
def f1(n: Int) -> Int:
    return n + 2
def main():
    var b: Array[Int, f1(1)] = [1, 2]
    print(len(b))
" "noMatchingInit"
#guard rejected "def f1(n: Int) -> Int:
    return n + 2
def main():
    var b: Array[Int, f1(1)] = [1, 2, 3]
    print(len(b))
" "noMatchingInit"
#guard prints "@always_inline(\"builtin\")
def f1(n: Int) -> Int:
    return n + 2
def g[n: Int]() -> Int where f1(n) == n + 2: return n
def h[k: Int]() -> Int: return g[k]()
def main():
    print(h[3]())
" ["3"]
#guard prints "@always_inline(\"builtin\")
def f1[k: Int](n: Int) -> Int:
    return n + k
def main():
    var b: Array[Int, f1[2](1)] = [1, 2, 3]
    print(len(b))
" ["3"]
#guard prints "@always_inline(\"builtin\")
def f1(n: Int) -> Int:
    var m = n * 2
    return m + 2
def main():
    var b = Array[Int, f1(1)](fill=4)
    var c: Array[Int, 4] = b.copy()
    print(c[3])
" ["4"]

end MojoGrimoireTest.Comptime.Bounds
