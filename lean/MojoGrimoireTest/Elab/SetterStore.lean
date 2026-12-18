import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of the assignments to a subscript read late (#1582): an element of an
`Int`, `n[I] = V`, and a subscript of a struct that declares `__getitem__`
and `__setitem__`. The setter takes the value before the index: the calls
in the index run first, but the value's subscripts read late are called,
and its places read, before the index's. `s[I] op= V` reads the element
after the value, then the setter loads and reads the index again: the calls
in the index run once, its subscripts read late twice. Each expected
outcome is the compiler's (the pinned nightly), as
`tests/sweep/operand-order/` records it. The programs are parsed from
text, one line per string, after the shared declarations.
-/

namespace MojoGrimoireTest.Elab.SetterStore

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations of the `h_` probes: `bump` and the getter of `R`
change `k`, the getter of `Z` changes `k` and gives 0. -/
private def intDecls : List String := [
  "struct R(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, mut k: Int) -> Int:",
  "        k += 1",
  "        print(\"get\", k)",
  "        return k * 10",
  "    def __setitem__(mut self, mut k: Int, v: Int):",
  "        self.a = v",
  "struct Z(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, mut k: Int) -> Int:",
  "        k += 1",
  "        print(\"zget\", k)",
  "        return 0",
  "    def __setitem__(mut self, mut k: Int, v: Int):",
  "        self.a = v",
  "def bump(mut k: Int) -> Int:",
  "    k += 1",
  "    print(\"bump\", k)",
  "    return k * 100",
  "def zc(mut k: Int) -> Int:",
  "    k += 1",
  "    print(\"zc\", k)",
  "    return 0",
  "def main():",
  "    var k = 1",
  "    var n = 7",
  "    var r = R()",
  "    var z = Z()"]

/-- The declarations of the `g_` probes: `bump` and the getter of `R`
change `k` and give it, and the getter and the setter of `S` print. -/
private def structDecls : List String := [
  "def bump(mut k: Int) -> Int:",
  "    k += 1",
  "    print(\"bump\", k)",
  "    return k",
  "struct R(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, mut k: Int) -> Int:",
  "        k += 1",
  "        print(\"get\", k)",
  "        return k",
  "    def __setitem__(mut self, mut k: Int, v: Int):",
  "        self.a = v",
  "def idr(ref x: Int) -> ref[x] Int:",
  "    return x",
  "struct S(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, i: Int) -> Int:",
  "        print(\"sget\", i)",
  "        return self.a",
  "    def __setitem__(mut self, i: Int, v: Int):",
  "        print(\"sset\", i, v)",
  "        self.a = v",
  "def main():",
  "    var k = 1",
  "    var r = R()",
  "    var s = S()"]

/-- Parses and runs the program of the declarations `ds` and the lines `ls`. -/
private def runOf (ds ls : List String) : Option Outcome :=
  (parse ("\n".intercalate (ds ++ ls))).toOption.map (run · 100000)

private def inInt (ls : List String) : Option Outcome :=
  runOf intDecls (ls ++ ["    print(n)", "    print(\"k\", k)"])

private def inStruct (ls : List String) : Option Outcome :=
  runOf structDecls (ls ++ ["    print(s.a)", "    print(\"k\", k)"])

-- Into an `Int`, the getter in the index is called before the value is read.
#guard inInt ["    n[z[k]] = k"] == some (.finished ["zget 2", "2", "k 2"])

-- `op=` calls the getter in the index twice, once to read the element after
-- the value and once to store it.
#guard inInt ["    n[z[k]] += bump(k)"] ==
  some (.finished ["bump 2", "zget 3", "zget 4", "207", "k 4"])
#guard inInt ["    n[z[k]] += r[k]"] ==
  some (.finished ["get 2", "zget 3", "zget 4", "27", "k 4"])
#guard inInt ["    n[z[k]] += k"] == some (.finished ["zget 2", "zget 3", "9", "k 3"])

-- A call in the index runs once.
#guard inInt ["    n[zc(k)] += r[k]"] == some (.finished ["zc 2", "get 3", "37", "k 3"])
#guard inInt ["    n[z[k]] = r[k]"] == some (.finished ["get 2", "zget 3", "20", "k 3"])

-- Through a struct's setter, `op=` reads the element with its getter after
-- the value, and the setter loads and reads the index again.
#guard inStruct ["    s[r[k]] += bump(k)"] ==
  some (.finished ["bump 2", "get 3", "sget 3", "get 4", "sset 4 2", "2", "k 4"])
#guard inStruct ["    s[r[k]] += r[k]"] ==
  some (.finished ["get 2", "get 3", "sget 3", "get 4", "sset 4 2", "2", "k 4"])
#guard inStruct ["    s[r[k]] += k"] ==
  some (.finished ["get 2", "sget 2", "get 3", "sset 3 2", "2", "k 3"])
#guard inStruct ["    s[bump(k)] += bump(k)"] ==
  some (.finished ["bump 2", "bump 3", "sget 2", "sset 2 3", "3", "k 3"])
#guard inStruct ["    s[bump(k)] += r[k]"] ==
  some (.finished ["bump 2", "get 3", "sget 2", "sset 2 3", "3", "k 3"])
#guard inStruct ["    s[k] += r[k]"] ==
  some (.finished ["get 2", "sget 2", "sset 2 2", "2", "k 2"])
#guard inStruct ["    s[k] += k"] == some (.finished ["sget 1", "sset 1 1", "1", "k 1"])
#guard inStruct ["    s[idr(k)] += bump(k)"] ==
  some (.finished ["bump 2", "sget 2", "sset 2 2", "2", "k 2"])
#guard inStruct ["    s[idr(k)] += r[k]"] ==
  some (.finished ["get 2", "sget 2", "sset 2 2", "2", "k 2"])

-- An element of an `Int` indexed by a subscript of a struct with a setter
-- calls that getter twice (#1577).
#guard runOf structDecls ["    var n = 7", "    n[s[0]] += 1", "    print(n)"] ==
  some (.finished ["sget 0", "sget 0", "8"])

-- The index of an `Int` that is itself an element of an `Int` is read after
-- the value: a reference there that the value invalidates is rejected.
#guard (runOf [] ["def low(mut ys: List[Int]) -> Int:", "    ys.append(5)", "    return 5",
    "def main():", "    var k = 7", "    var ys: List[Int] = [0, 0]", "    ref r = ys[0]",
    "    k[r][0] = low(ys)", "    print(k)"]).any
  (· matches .rejected ⟨_, .invalidatedReference _⟩)

-- `op=` into an `Int` element uses the operator of the `Int`, never a
-- reflected method of the value's type (`j_radd_*`, with a value that copies).
private def radd : List String := [
  "@fieldwise_init",
  "struct V(ImplicitlyCopyable, Movable):",
  "    var a: Int",
  "    def __radd__(self, o: Int) -> Int:",
  "        return o + self.a"]

#guard (runOf (radd ++ structDecls) ["    var v = V(4)", "    s[k] += v"]).any
  (· matches .rejected ⟨_, .typeMismatch ..⟩)
#guard (runOf (radd ++ structDecls) ["    var n = 0", "    var v = V(4)", "    n[k] += v"]).any
  (· matches .rejected ⟨_, .typeMismatch ..⟩)

-- The calls in a key of any type run once (`j_strkey_C`).
#guard runOf ["struct K(Movable):", "    var a: Int", "    def __init__(out self):",
    "        self.a = 0", "    def __getitem__(self, i: String) -> Int:",
    "        print(\"kget\", i)", "        return self.a",
    "    def __setitem__(mut self, i: String, v: Int):", "        print(\"kset\", i, v)",
    "        self.a = v", "def name(mut k: Int) -> String:", "    k += 1",
    "    print(\"name\", k)", "    return String(k)"] (structDecls ++
    ["    var t = K()", "    t[name(k)] += bump(k)", "    print(t.a, k)"]) ==
  some (.finished ["name 2", "bump 3", "kget 2", "kset 2 3", "3 3"])

-- A getter in the value that returns a reference is called before the
-- index's getter, and the reference read after it (`j_refval_N`).
#guard runOf ["struct Q(Movable):", "    var a: Int", "    def __init__(out self):",
    "        self.a = 0", "    def __getitem__(ref self, i: Int) -> ref[self] Int:",
    "        print(\"qget\", i)", "        return self.a"] (intDecls ++
    ["    var q = Q()", "    n[z[q.a]] = q[0]", "    print(n, q.a)"]) ==
  some (.finished ["qget 0", "zget 1", "1 1"])

-- A getter that takes the key `var` uses it up, whether a transfer or the
-- temporary of a call, so the setter's use of it is uninitialized
-- (`j_varkey_*`); a getter that borrows it leaves it to the setter.
private def varKey (getter : String) : List String := [
  "struct KS(Movable):", "    var a: Int", "    def __init__(out self):", "        self.a = 0",
  "    def __getitem__(self, " ++ getter ++ ": String) -> Int:", "        print(\"get\", i)",
  "        return self.a", "    def __setitem__(mut self, var i: String, v: Int):",
  "        print(\"set\", i, v)", "        self.a = v", "def key() -> String:", "    return \"a\"",
  "def main():", "    var ks = KS()", "    var k = String(\"b\")"]

#guard (runOf (varKey "var i") ["    ks[k^] += 1"]).any
  (· matches .rejected ⟨_, .uninitializedUse ..⟩)
#guard (runOf (varKey "var i") ["    ks[key()] += 1"]).any
  (· matches .rejected ⟨_, .uninitializedUse ..⟩)
#guard runOf (varKey "i") ["    ks[key()] += 1", "    ks[k^] += 1", "    print(ks.a)"] ==
  some (.finished ["get a", "set a 1", "get b", "set b 2", "2"])

end MojoGrimoireTest.Elab.SetterStore
