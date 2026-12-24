import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Driver.Main

/-!
Tests of a subscript read late passed `mut` and stored back whose setter
takes its index `mut`: the setter may change the index only when it is a
place that may change, or a reference into one that a getter called in
its turn returns. Each expected outcome is the compiler's (the pinned
nightly), as `tests/sweep/operand-order/` records it. The programs are
parsed from text, one line per string, after the shared declarations.
-/

namespace MojoGrimoireTest.Check.SetterIndexMut

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- `D` prints its number when it dies; the getter of `GDMS` takes a `D`
`ref` and its setter takes it `mut`, as that of `GI` takes an `Int` and
that of `RI` one its getter takes `ref`; that
of `H` returns a reference into its receiver; `bump` and `W.bump` add one
to their `mut` argument. -/
private def decls : List String := [
  "struct D(Movable):",
  "    var n: Int",
  "    def __init__(out self, n: Int):",
  "        self.n = n",
  "    def __del__(deinit self):",
  "        print(\"del\", self.n)",
  "struct H(Movable):",
  "    var d: D",
  "    def __init__(out self, n: Int):",
  "        self.d = D(n)",
  "    def __getitem__(ref self, i: Int) -> ref[self] D:",
  "        return self.d",
  "    def __setitem__(mut self, i: Int, var v: D):",
  "        self.d = v^",
  "struct GDMS(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, ref d: D) -> Int:",
  "        print(\"gdmsget\", d.n)",
  "        return d.n",
  "    def __setitem__(mut self, mut d: D, v: Int):",
  "        d.n += 100",
  "        print(\"gdmsset\", d.n, v)",
  "        self.a = v",
  "struct GI(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, i: Int) -> Int:",
  "        return i",
  "    def __setitem__(mut self, mut i: Int, v: Int):",
  "        self.a = v",
  "struct GRI(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, ref i: Int) -> ref[i] Int:",
  "        print(\"griget\", i)",
  "        return i",
  "    def __setitem__(mut self, ref i: Int, v: Int):",
  "        self.a = v",
  "struct W(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def bump(self, mut a: Int):",
  "        a += 1",
  "struct RI(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, ref i: Int) -> Int:",
  "        return i",
  "    def __setitem__(mut self, mut i: Int, v: Int):",
  "        self.a = v",
  "def fid(a: Int) -> Int:",
  "    return a",
  "def bump(mut a: Int):",
  "    a += 1",
  "    print(\"bump\", a)"]

/-- Runs the program of the declarations, the function `f` that takes `d`,
`h`, `k` and `rg`, its lines `ls` as its body, and a `main` that calls it. -/
private def runOf (ls : List String) : Option Outcome :=
  (parse ("\n".intercalate (decls ++ ["def f(d: D, h: H, k: Int, rg: GRI):", "    var g = GDMS()"] ++
    ls.map ("    " ++ ·) ++ ["def main():", "    var d = D(3)", "    var h = H(4)", "    f(d, h, 1, GRI())",
    "    print(\"end\")"]))).toOption.map (run · 100000)

/-- Whether the program of the lines `ls` is rejected as `immutablePlace`. -/
private def immutable (ls : List String) : Bool :=
  (runOf ls).any (· matches .rejected ⟨_, .immutablePlace _⟩)

-- The index is a `read` parameter, or a reference into one.
#guard immutable ["bump(g[d])"]
#guard immutable ["bump(g[h[0]])"]

-- A value built for the index, and a method's argument.
#guard immutable ["var gi = GI()", "bump(gi[5])"]
#guard immutable ["var w = W()", "w.bump(g[d])"]
#guard immutable ["var w = W()", "w.bump(g[h[0]])"]

-- An index that is a subscript read late, which the getter takes by value,
-- is stored back by its own setter: its receiver, and the indices that its
-- setter takes `mut`, must be places that may change.
#guard runOf ["var gi = GI()", "var gr = GRI()", "bump(gi[gr[k]])"] ==
  some (.finished ["griget 1", "bump 2", "griget 1", "del 4", "del 3", "end"])
#guard runOf ["var gi = GI()", "var gr = GRI()", "var w = W()", "w.bump(gi[gr[k]])"] ==
  some (.finished ["griget 1", "griget 1", "del 4", "del 3", "end"])
#guard immutable ["var gi = GI()", "bump(gi[rg[k]])"]
-- Taken in its turn, a reference that may not be changed through is no
-- index a setter changes; nor is one into an index saved by value.
#guard immutable ["var ri = RI()", "var gr = GRI()", "var vk = 1", "ri[gr[[vk]]] = 5"]
#guard immutable ["var ri = RI()", "var gr = GRI()", "var vk = 1", "ri[gr[[vk]]] += 1"]
#guard immutable ["var gi = GI()", "gi[fid(k)] += 1"]
#guard immutable ["var gi = GI()", "var g2 = GI()", "var vk = 1", "gi[g2[rg[fid(vk)]]] += 1"]
#guard runOf ["var gi = GI()", "var g2 = GI()", "var vk = 1", "gi[g2[rg[vk]]] += 1", "print(vk)"] ==
  some (.finished ["griget 1", "griget 1", "griget 1", "1", "del 4", "del 3", "end"])
#guard immutable ["var gi = GI()", "var g2 = GI()", "bump(gi[g2[k]])"]

-- A getter that returns a reference that may not be changed through, into
-- a temporary index, is stored back by its setter; one whose reference may
-- be changed through is passed as it is, whatever its receiver.
#guard runOf ["var gr = GRI()", "var vk = 1", "bump(gr[[vk]])", "print(vk)"] ==
  some (.finished ["griget 1", "bump 2", "1", "del 4", "del 3", "end"])
#guard runOf ["var gi = GI()", "var gr = GRI()", "var vk = 1", "gi[gr[[vk]]] = 5", "print(vk)"] ==
  some (.finished ["griget 1", "1", "del 4", "del 3", "end"])
#guard runOf ["var gi = GI()", "var gr = GRI()", "var vk = 1", "gi[gr[[vk]]] += 1", "print(vk)"] ==
  some (.finished ["griget 1", "griget 1", "1", "del 4", "del 3", "end"])
#guard runOf ["var gr = GRI()", "bump(gr[3])"] ==
  some (.finished ["griget 3", "bump 4", "del 4", "del 3", "end"])
#guard runOf ["var gr = GRI()", "var w = W()", "var vk = 1", "w.bump(gr[[vk]])", "print(vk)"] ==
  some (.finished ["griget 1", "1", "del 4", "del 3", "end"])
#guard immutable ["bump(rg[[k]])"]
#guard immutable ["bump(rg[3])"]
#guard runOf ["var gi = GI()", "var vk = 1", "bump(gi[rg[vk]])", "print(vk)"] ==
  some (.finished ["griget 1", "bump 2", "griget 1", "1", "del 4", "del 3", "end"])
#guard immutable ["var gi = GI()", "bump(gi[rg[k]])"]

-- An index that may change runs.
#guard runOf ["var e = D(5)", "bump(g[e])", "print(e.n)"] ==
  some (.finished ["gdmsget 5", "bump 6", "gdmsset 105 6", "105", "del 105", "del 4", "del 3", "end"])

end MojoGrimoireTest.Check.SetterIndexMut
