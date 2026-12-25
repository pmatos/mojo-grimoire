import MojoGrimoire.Driver.Main
import MojoGrimoireTest.SourceLines

/-!
Tests of what a program's own structs give late: a type's attributes, the type that
a written slice takes, constants of a struct, tuples of `Self`, and values that a getter
gives and a method changes (#2047). The rules are checked by the probes of
`tests/sweep/own-methods/`; this is one test of each part of them. Each verdict is the pinned
compiler's.
-/

namespace MojoGrimoireTest.Parse.LateValues

open MojoGrimoire.Check MojoGrimoire.Driver MojoGrimoire.Parse MojoGrimoire.Interp
open MojoGrimoireTest.SourceLines

private def prints (ls out : List String) : Bool := runLines ls == some (.finished out)

/-- Whether the program whose lines are `ls` is rejected with an error of the class
`error`. -/
private def rejected (ls : List String) (error : String) : Bool :=
  match readLines ls, runLines ls with
  | .error (.rejected r), _ | _, some (.rejected r) => CheckError.className r.error == error
  | _, _ => false

-- A constant of a struct is a condition through its `__bool__`.
#guard prints [
    "@fieldwise_init",
    "struct A(ImplicitlyCopyable):",
    "    var n: Int",
    "    def __bool__(self) -> Bool: return self.n > 3",
    "def main():",
    "    comptime X = A(4)",
    "    comptime if X: print(\"big\")",
    "    else: print(\"small\")",
    "    comptime if A(2): print(\"big\")",
    "    else: print(\"small\")",
    "    comptime if not X: print(\"no\")",
    "    comptime if X and True: print(\"and\")"]
  ["big", "small", "and"]
#guard rejected [
    "@fieldwise_init",
    "struct A(ImplicitlyCopyable):",
    "    var n: Int",
    "    def __bool__(self) -> Int: return self.n",
    "def main():",
    "    comptime X = A(4)",
    "    comptime if X: print(\"big\")"]
  "missingMethod"

-- Several indices after a constant are a subscript of its value.
#guard prints [
    "@fieldwise_init",
    "struct A(ImplicitlyCopyable):",
    "    var n: Int",
    "    def __getitem__(self, *i: Int) -> Int: return len(i) * self.n",
    "def main():",
    "    comptime X = A(3)",
    "    print(X[1, 2, 3], X[1], X[1, 2])"]
  ["9 3 6"]
#guard prints [
    "@fieldwise_init",
    "struct A(ImplicitlyCopyable):",
    "    var n: Int",
    "    def __getitem__(self, i: Int, j: Int) -> Int: return i + j * self.n",
    "    def __getitem__(self, i: Int) -> Int: return i * self.n",
    "    def __getitem__(self, *, k: Int, j: Int) -> Int: return k - j",
    "def f[a: A]():",
    "    print(a[1, 2], a[3], a[k=5, j=1])",
    "def main():",
    "    comptime X = A(3)",
    "    f[X]()",
    "    comptime y = X[1, 2]",
    "    var z = 4",
    "    print(y, X[z, 1], X[z, z] + X[0, 1])"]
  ["7 9 4", "7 7 19"]

-- An attribute of a type needs a static `__getattr__`.
#guard rejected [
    "@fieldwise_init",
    "struct A(Movable):",
    "    var n: Int",
    "    def __getattr__(self, name: String) -> Int: return 1",
    "def main(): print(A.foo)"]
  "typeMismatch"
#guard prints [
    "@fieldwise_init",
    "struct F(Movable):",
    "    var n: Int",
    "    @staticmethod",
    "    def __call__(i: Int) -> Int: return i",
    "    @staticmethod",
    "    def __getattr__(name: String) -> Int: return name.byte_length()",
    "def main():",
    "    var f = F(1)",
    "    print(f(5), F(1)(6), f.foo, F(2).xy)"]
  ["5 6 3 2"]
#guard prints [
    "@fieldwise_init",
    "struct A(Movable):",
    "    var n: Int",
    "    @staticmethod",
    "    def __getattr__(name: String) -> Int: return name.byte_length()",
    "    @staticmethod",
    "    def g() -> Int: return 5",
    "    comptime K = 7",
    "def main():",
    "    print(A.foo, A.g(), A.K, A.xy + 1)",
    "    var a = A(3)",
    "    print(a.foo, a.K)"]
  ["3 5 7 3", "3 7"]

-- A written slice takes the one type that fits; two that fit are ambiguous.
#guard prints [
    "from std.builtin.builtin_slice import ContiguousSlice, StridedSlice",
    "@fieldwise_init",
    "struct G(Movable):",
    "    var n: Int",
    "    def __getitem__(self, s: StridedSlice) -> String: return \"T\"",
    "def main():",
    "    var g = G(1)",
    "    print(g[1:2:3])"]
  ["T"]
#guard prints [
    "from std.builtin.builtin_slice import ContiguousSlice, StridedSlice",
    "@fieldwise_init",
    "struct G(Movable):",
    "    var n: Int",
    "    def __getitem__(self, s: ContiguousSlice) -> String: return \"C\"",
    "    def __getitem__(self, s: Slice) -> String: return \"S\"",
    "def main():",
    "    var g = G(1)",
    "    print(g[1:2:3])"]
  ["S"]
#guard rejected [
    "from std.builtin.builtin_slice import ContiguousSlice, StridedSlice",
    "@fieldwise_init",
    "struct G(Movable):",
    "    var n: Int",
    "    def __getitem__(self, s: Slice) -> String: return \"S\"",
    "    def __getitem__(self, s: ContiguousSlice) -> String: return \"C\"",
    "    def __getitem__(self, s: StridedSlice) -> String: return \"T\"",
    "def main():",
    "    var g = G(1)",
    "    print(g[1:2])"]
  "ambiguousCall"
#guard rejected [
    "from std.builtin.builtin_slice import ContiguousSlice, StridedSlice",
    "def main():",
    "    var s = StridedSlice(1, 5, 2)",
    "    print(s.start, s.end, s.step)",
    "    var i = s.indices(4)",
    "    print(i[0], i[1], i[2])"]
  "unknownAttribute"

-- A type of tuples may name elements that cannot be moved.
#guard prints [
    "trait D(Movable):",
    "    def dm(self, o: Self) -> Tuple[Self, Self]: ...",
    "@fieldwise_init",
    "struct A(D, ImplicitlyCopyable):",
    "    var n: Int",
    "    def dm(self, o: Self) -> Tuple[Self, Self]: return (A(self.n), A(o.n))",
    "def f[T: D](a: T, b: T) -> Tuple[T, T]: return a.dm(b)",
    "def main():",
    "    var r = f(A(1), A(2))",
    "    print(r[0].n, r[1].n)"]
  ["1 2"]
#guard prints [
    "struct N:",
    "    var n: Int",
    "    def __init__(out self): self.n = 1",
    "def f(t: Tuple[N, N]): print(t[0].n)",
    "def main(): print(1)"]
  ["1"]

-- Values of a `DivModable` parameter can be copied and moved.
#guard prints [
    "from std.math import DivModable",
    "def f[T: DivModable](var a: T) -> T: return a^",
    "def main(): print(f(17))"]
  ["17"]

-- What a getter gives is changed in a copy, which the setter stores.
#guard prints [
    "struct Gg(Movable):",
    "    var n: List[Int]",
    "    def __init__(out self): self.n = [1, 2, 3, 4]",
    "    def __getitem__(self, i: Int) -> Int:",
    "        print(\"g1\", i)",
    "        return self.n[i]",
    "    def __getitem__(self, i: Int, j: Int) -> List[Int]:",
    "        print(\"g2\", i, j)",
    "        return [self.n[i], self.n[j]]",
    "    def __setitem__(mut self, i: Int, v: Int):",
    "        print(\"s1\", i, v)",
    "        self.n[i] = v",
    "    def __setitem__(mut self, i: Int, j: Int, v: List[Int]):",
    "        print(\"s2\", i, j, v)",
    "        self.n[i] = v[0]",
    "        self.n[j] = v[1]",
    "def f(mut x: List[Int], mut n: Int):",
    "    x[0] += 1",
    "    n += 10",
    "def main():",
    "    var g = Gg()",
    "    var k = 0",
    "    f(g[0, 1], g[2])",
    "    f(g[0, k + 1], k)",
    "    print(g.n, k, len(g[2, 3]), g[1, 2][0])",
    "    g[0, 1].append(5)",
    "    print(g.n)"]
  ["g2 0 1", "g1 2", "s1 2 13", "s2 0 1 [2, 2]", "g2 0 1", "s2 0 1 [3, 2]", "g2 2 3",
    "g2 1 2", "[3, 2, 13, 4] 10 2 2", "g2 0 1", "s2 0 1 [3, 2, 5]", "[3, 2, 13, 4]"]
#guard prints [
    "struct Gg(Movable):",
    "    var n: Int",
    "    def __init__(out self): self.n = 1",
    "    def __getitem__(self, i: Int) -> List[Int]:",
    "        print(\"g\", i)",
    "        return [i, i + 1]",
    "    def __setitem__(mut self, i: Int, v: List[Int]): print(\"s\", i, v)",
    "def ee(n: Int) -> Int:",
    "    print(\"e\", n)",
    "    return n",
    "def main() raises:",
    "    var g = Gg()",
    "    g[3].append(3)",
    "    g[ee(3)].append(ee(4))",
    "    print(g[2].pop())",
    "    g[5].reverse()",
    "    g[6].clear()",
    "    g[7].extend([1, 2])",
    "    print(g[8].index(9), len(g[1]))"]
  ["g 3", "s 3 [3, 4, 3]", "e 3", "e 4", "g 3", "s 3 [3, 4, 4]", "g 2", "s 2 [2]", "3",
    "g 5", "s 5 [6, 5]", "g 6", "s 6 []", "g 7", "s 7 [7, 8, 1, 2]", "g 8", "g 1", "1 2"]

-- `and` and `or` ask a struct for its truth, also beside a function whose arguments bind.
#guard prints [
    "struct B:",
    "    var n: Int",
    "    def __init__(out self, n: Int): self.n = n",
    "    def __bool__(self) -> Bool: return self.n > 0",
    "def f(*a: Int) -> Int: return len(a)",
    "def main():",
    "    var b = B(1)",
    "    print(b and True, b or False, f(1, 2))"]
  ["True True 2"]

end MojoGrimoireTest.Parse.LateValues
