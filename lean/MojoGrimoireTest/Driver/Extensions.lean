import MojoGrimoireTest.Driver.Files

/-!
Tests of extensions of a struct (#2503). Each expected outcome is the compiler's, as
`tests/sweep/extensions` and the five folders beside it record it; the comment before a check names
the probes with the same shape.
-/

namespace MojoGrimoireTest.Driver.Extensions

open MojoGrimoireTest.Driver.Files

/-- A run of the one file with the lines `ls` after a struct `P` that holds an `Int`. -/
private def run (ls : List String) : Result :=
  runFiles [("main", ["@fieldwise_init", "struct P(Copyable):", "    var x: Int"] ++ ls)]

private def printing (e : String) : List String := ["def main():", s!"    print({e})"]

/-- An extension with one line in its body, and a `main` that prints `e`. -/
private def with_ (member e : String) : Result := run (["__extension P:", "    " ++ member] ++ printing e)

-- Members of every kind (`cl_*`, `d_*`).
#guard with_ "def f(self) -> Int: return self.x + 1" "P(1).f()" == .prints ["2"]
#guard with_ "comptime K = 4" "P.K, P(1).K" == .prints ["4 4"]
#guard with_ "def __init__(out self, a: Int, b: Int): self.x = a * b" "P(2, 3).x" == .prints ["6"]
#guard with_ "def x(self): pass" "1" == .linkError .duplicate "main.mojo" 5

-- A method is checked as a free function: `self` is not required (`rc_no_self_*`), an operator is none (`nm_*`).
#guard with_ "def f() -> Int: return 1" "P.f()" == .prints ["1"]
#guard with_ "def f() -> Int: return 1" "P(1).f()" == .rejected "arityMismatch"
#guard with_ "def __add__(self, o: Self) -> Int: return 1" "1" == .rejected "notAMethod"

-- A bare name is a member of this extension, never a field (`sc_*`, `bp_bare_field`).
#guard with_ "def print(self): print(self.x)" "1" == .rejected "typeMismatch"
#guard with_ "def f(self) -> Int: return x" "1" == .rejected "unknownVariable"

private def conforming (body : List String) : List String :=
  ["trait T:", "    def t(self) -> Int: ...", "def g[A: T](a: A) -> Int: return a.t()"] ++ body

private def given : List String := ["__extension P(T):", "    def t(self) -> Int: return self.x + 20"]

private def make : List String := ["def make() -> P: return P(3)"]

-- A conformance holds once the head of the extension was checked: by its turn above the use, or by a lookup of a
-- member (`k1_*`).
#guard run (conforming (given ++ make ++ printing "g(make())")) == .prints ["23"]
#guard run (conforming (printing "g(make())" ++ given ++ make)) == .rejected "typeMismatch"
#guard run (conforming (printing "g(P(1))" ++ given)) == .prints ["21"]

-- The trait's default is not taken, and what holds a value does not have the trait (`c_default`, `hd_*`).
#guard run (["trait D:", "    def d(self) -> Int: return 1", "__extension P(D): pass"] ++ printing "1")
  == .rejected "traitConformance"
private def writable : List String := ["__extension P(Writable):",
  "    def write_to(self, mut w: Some[Writer]): w.write(\"P\")", "    def write_repr_to(self, mut w: Some[Writer]): w.write(\"R\")"]
#guard run (writable ++ printing "P(1)") == .prints ["P"]
#guard run (writable ++ printing "Optional(P(1))") == .rejected "notPrintable"

-- A type of the library (`lb_*`).
#guard runFiles [("main", ["__extension List:", "    def b(self) -> Int: return len(self)",
  "    def a(self) -> Int: return self.b()", "def main():", "    var xs: List[Int] = [1, 2, 3]", "    print(xs.a())"])] == .prints ["3"]

private def structFile : String × List String := ("a", ["@fieldwise_init", "struct P(Copyable):", "    var x: Int"])

private def extensionFile : String × List String :=
  ("b", ["from a import P", "__extension P:", "    def f(self) -> Int: return self.x + 10"])

-- Another file's extension is seen through `import *`, not through `import b` (`m_other_*`).
#guard runFiles [("main", ["from a import P", "from b import *"] ++ printing "P(1).f()"), structFile, extensionFile]
  == .prints ["11"]
#guard runFiles [("main", ["from a import P", "import b"] ++ printing "P(1).f()"), structFile, extensionFile]
  == .rejected "unknownAttribute"

private def getterFile (n : Nat) (m : String) : String × List String := (m, ["from a import P", "__extension P:",
  s!"    def __getitem__(self, i: Int) -> Int: return self.x + i + {n}", s!"    comptime K = {n}",
  s!"def g{m}() -> Int: return P(10)[5] + P.K"])

-- So is what the language calls, and each file reads its own constant (`sy_getitem_*`, `hc_*`).
#guard runFiles [("main", ["from a import P", "import b", "def main(): print(P(10)[5])"]), structFile, getterFile 3 "b"]
  == .rejected "notAList"
#guard runFiles [("main", ["import b", "import c", "def main(): print(b.gb(), c.gc())"]), structFile, getterFile 3 "b",
  getterFile 4 "c"] == .prints ["21 23"]

-- A call through a trait runs the method that meets the requirement, by the trait's names (`kw_*`, `tn_*`).
#guard run (["trait T:", "    def f(self, a: Int, b: Int) -> Int: ...", "__extension P(T):",
  "    def f(self, b: Int, a: Int, c: Int) -> Int: return 100", "    def f(self, b: Int, a: Int) -> Int: return b * 10 + a",
  "def g[X: T](x: X) -> Int: return x.f(a=3, b=4)"] ++ printing "g(P(1))") == .prints ["34"]

-- Of several requirements with one name, the arguments tell which one a call is of (`bt_*`).
#guard run (["trait T:", "    def f(self) -> Int: ...", "trait U(T):", "    def f(self, n: Int) -> Int: ...", "__extension P(U):",
  "    def f(self) -> Int: return 1", "    def f(self, n: Int) -> Int: return n",
  "def g[X: U](x: X) -> Int: return x.f() + x.f(4) + X.f(x)"] ++ printing "g(P(1))") == .prints ["6"]

-- A member type that only an extension's trait promises is what the trait says (`at_*`, `at2_*`).
#guard run (["    comptime E = Int", "trait C:", "    comptime E: Copyable", "__extension P(C): pass",
  "def g[X: C](x: X):", "    var e: X.E = 5"] ++ printing "g(P(1))") == .rejected "typeMismatch"

-- Of several bounds that ask for the member, the last by name decides (`mb_*`).
private def both (ours theirs : String) : List String := ["trait T0:", "    comptime E: Copyable & Deinitable", "trait T1:",
  "    comptime E: Copyable & Deinitable", "@fieldwise_init", s!"struct Q({ours}, Copyable):", "    comptime E = Int",
  "    var y: Int", s!"__extension Q({theirs}): pass", "def g[X: T0 & T1](x: X, e: X.E) -> Int: return 5", "def main(): print(g(Q(1), 7))"]
#guard runFiles [("main", both "T0" "T1")] == .rejected "typeMismatch"
#guard runFiles [("main", both "T1" "T0")] == .prints ["5"]

-- Each of two requirements of one name has its own parameters after `*` (`rm_*`).
#guard run ["trait T:", "    def f(self, c: Float64, *, b: Bool) -> Int: ...", "    def f(self, c: Bool, d: Int) -> Int: ...",
  "__extension P(T):", "    def f(self, q: Bool, r: Int) -> Int: return 2", "    def f(self, c: Float64, *, b: Bool) -> Int: return 1",
  "def main(): print(P(3).f(1.5, b=True))"] == .prints ["1"]

-- A getter whose `where` is false leaves the choice to the others, and none of them may fit (`gc_*`, `wg_*`).
private def getters (use : String) : List String := ["struct R[n: Int](Copyable):", "    def __init__(out self): pass",
  "    def __getitem__(self, x: Float64, k: Int) -> Int where Self.n > 2: return 1",
  "    def __getitem__(self, x: Float64) -> Int: return 2", "    def __getitem__(self, i: Int) -> Int: return 3", "def main(): print(" ++ use ++ ")"]
#guard runFiles [("main", getters "R[2]()[3], R[2]()[1.5], R[3]()[1.5, 1]")] == .prints ["3 2 1"]
#guard runFiles [("main", getters "R[2]()[1.5, 1]")] == .rejected "noMatchingMethod"

-- A default value stays with its method when an earlier one of the name is left out or has brackets (`dk_*`).
private def beside (first use : String) : List String := ["struct R[n: Int](Copyable):", "    def __init__(out self): pass",
  first, "    def f(self, i: Int, by: Int = 4) -> Int: return i * by", "    def g(self) -> Int: return self.f(2)", "def main(): print(" ++ use ++ ")"]
#guard runFiles [("main", beside "    def f(self, i: String) -> Int where Self.n > 2: return 1\n    def f(self, i: Bool) -> Int: return 0"
  "R[2]().f(3), R[2]().g(), R[3]().f(3)")] == .prints ["12 8 12"]
#guard runFiles [("main", beside "    def f[T: Writable](self, i: T, j: T, k: T) -> Int: return 1" "R[2]().f(3), R[2]().g(), R[2]().f(1, 1, 1)")]
  == .prints ["12 8 1"]

-- A type that names a member looks it up: in a field at the turn of the struct, in a method after all functions (`gt_*`).
private def generic (field method : String) : List String := ["trait T:", "    def t(self) -> Int: ...",
  "def g[X: T](x: X) -> Int: return x.t()", "@fieldwise_init", "struct Q[U: Copyable & Deinitable](Copyable):",
  "    comptime E = Int", "    var y: " ++ field, "    def m(self, z: " ++ method ++ "): pass", "def h(q: Q[Int]) -> Int: return g(q)",
  "__extension Q(T):", "    def t(self) -> Int: return 20", "def main(): print(h(Q[Int](1)))"]
#guard runFiles [("main", generic "Self.U" "Int")] == .prints ["20"]
#guard runFiles [("main", generic "Int" "Self.E")] == .rejected "typeMismatch"

-- An unknown bound of a method comes after the errors of functions, unless one calls it (`gw_*`, `gb_called_*`).
private def unbound (body : String) : List String := ["    def w(self): pass", "def h(p: P) -> Int: " ++ body,
  "__extension P:", "    def z[H: Nope](self, h: H): pass", "def main(): print(1)"]
#guard run (unbound "return \"a\"") == .rejected "typeMismatch"
#guard run (unbound "return p.z(3)") == .rejected "unknownVariable"

-- A requirement that holds `Self` in another type is asked of an extension too, once (`ge_open_*`).
private def asked (ours theirs : List String) : List String := ours ++ ["trait T:", "    def f(self, o: List[Self]) -> Int: ...",
  "__extension P(T):"] ++ theirs ++ ["def main(): print(1)"]
private def fitting : List String := ["    def f(self, o: List[Self]) -> Int: return 1"]
#guard run (asked [] fitting) == .prints ["1"]
#guard run (asked [] ["    pass"]) == .rejected "traitConformance"
#guard run (asked fitting fitting) == .rejected "traitConformance"

-- An initializer of a library type, and a constant with the name of a parameter of it (`li_*`, `pname_*`).
#guard runFiles [("main", ["__extension List:", "    def __init__(out self, a: Int, b: Bool): self = Self()",
  "def main(): print(len(List[Int](3, True)))"])] == .prints ["0"]
#guard runFiles [("main", ["__extension Dict:", "    comptime K = 3", "def main(): print(1)"])]
  == .linkError .duplicate "main.mojo" 2

end MojoGrimoireTest.Driver.Extensions
