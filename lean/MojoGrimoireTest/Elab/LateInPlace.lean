import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of `s[I] op= V` and of `s[I]` passed `mut` where `s` is a struct that
declares `__getitem__` (#1582): through a getter that returns a mutable
reference, the in-place operator changes the element and no setter runs;
through a setter, the getter's result is a temporary that the operator
changes and the setter stores back. Each expected outcome is the
compiler's (the pinned nightly). The programs are parsed from text, one
line per string, after the shared declarations.
-/

namespace MojoGrimoireTest.Elab.LateInPlace

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- `T`'s getter returns a reference beside a setter, `G`'s with no setter;
`S`, `SV` and `SS` have a getter that returns a value, an `Int`, a struct
with `__iadd__` and a `String`, and a setter. `SE`'s element has `__add__`
but no `__iadd__`. Each getter and setter prints its index. -/
private def decls : List String := [
  "struct T(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(ref self, i: Int) -> ref[self] Int:",
  "        print(\"tget\", i)",
  "        return self.a",
  "    def __setitem__(mut self, i: Int, v: Int):",
  "        print(\"tset\", i, v)",
  "        self.a = v",
  "struct G(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(ref self, i: Int) -> ref[self] Int:",
  "        print(\"gget\", i)",
  "        return self.a",
  "struct S(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 5",
  "    def __getitem__(self, i: Int) -> Int:",
  "        print(\"sget\", i)",
  "        return self.a",
  "    def __setitem__(mut self, i: Int, v: Int):",
  "        print(\"sset\", i, v)",
  "        self.a = v",
  "@fieldwise_init",
  "struct V(Copyable, Movable):",
  "    var n: Int",
  "    def __iadd__(mut self, o: Int):",
  "        print(\"iadd\", self.n, o)",
  "        self.n += o",
  "@fieldwise_init",
  "struct E(ImplicitlyCopyable, Movable):",
  "    var v: Int",
  "    def __add__(self, o: Int) -> E:",
  "        return E(self.v + o)",
  "struct SV(Movable):",
  "    var a: V",
  "    def __init__(out self):",
  "        self.a = V(0)",
  "    def __getitem__(self, i: Int) -> V:",
  "        print(\"vget\", i)",
  "        return self.a.copy()",
  "    def __setitem__(mut self, i: Int, v: V):",
  "        print(\"vset\", i, v.n)",
  "        self.a = v.copy()",
  "struct SE(Movable):",
  "    var e: E",
  "    def __init__(out self):",
  "        self.e = E(5)",
  "    def __getitem__(ref self, i: Int) -> ref [self] E:",
  "        return self.e",
  "    def __setitem__(mut self, i: Int, v: E):",
  "        self.e = v",
  "struct SS(Movable):",
  "    var a: String",
  "    def __init__(out self):",
  "        self.a = \"x\"",
  "    def __getitem__(self, i: Int) -> String:",
  "        print(\"strget\", i)",
  "        return self.a",
  "    def __setitem__(mut self, i: Int, v: String):",
  "        print(\"strset\", i, v)",
  "        self.a = v",
  "def bump(mut k: Int) -> Int:",
  "    k += 1",
  "    print(\"bump\", k)",
  "    return k",
  "def inc(mut x: Int, y: Int):",
  "    print(\"inc\", x, y)",
  "    x += y",
  "def main():",
  "    var k = 0",
  "    var t = T()",
  "    var g = G()",
  "    var s = S()",
  "    var sv = SV()",
  "    var ss = SS()"]

/-- Runs the declarations followed by the lines `ls` of `main`. -/
private def runOf (ls : List String) : Option Outcome :=
  (parse ("\n".intercalate (decls ++ ls.map ("    " ++ ·)))).toOption.map (run · 100000)

-- A getter that returns a mutable reference: `op=` changes the element through it, and no setter runs.
#guard runOf ["t[0] += 1", "print(t.a)"] ==
  some (.finished ["tget 0", "1"])

-- Its index's calls run in step 1, then the value's, and the getter once.
#guard runOf ["t[bump(k)] += bump(k)", "print(t.a, k)"] ==
  some (.finished ["bump 1", "bump 2", "tget 1", "2 2"])

-- A getter with no setter gives a place, located in step 1.
#guard runOf ["g[bump(k)] += bump(k)", "print(g.a, k)"] ==
  some (.finished ["bump 1", "gget 1", "bump 2", "2 2"])

-- Passed `mut`, it takes its turn with the plain places.
#guard runOf ["inc(t[0], s[1])", "print(t.a)"] ==
  some (.finished ["sget 1", "tget 0", "inc 0 5", "5"])

-- Through a setter, a struct element's `__iadd__` changes the getter's temporary, which the setter stores.
#guard runOf ["sv[bump(k)] += bump(k)", "print(sv.a.n, k)"] ==
  some (.finished ["bump 1", "bump 2", "vget 1", "iadd 0 2", "vset 1 2", "2 2"])

-- So does a `String` element's.
#guard runOf ["ss[bump(k)] += \"y\"", "print(ss.a, k)"] ==
  some (.finished ["bump 1", "strget 1", "strset 1 xy", "xy 1"])

-- A subscript of a struct passed `mut` is a temporary that its setter stores back.
#guard runOf ["inc(s[bump(k)], s[k])", "print(s.a, k)"] ==
  some (.finished ["bump 1", "sget 1", "sget 1", "inc 5 5", "sset 1 10", "10 1"])

-- A struct element must declare the in-place operator.
#guard (runOf ["var se = SE()", "se[0] += 1"]).any (· matches .rejected ⟨_, .missingMethod ..⟩)

end MojoGrimoireTest.Elab.LateInPlace
