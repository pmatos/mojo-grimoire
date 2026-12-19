import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of a store into an element of an `Int` whose index calls a getter
read late (#1582): the store reads the index after the value, and the
getter destroys what it last uses once its arguments are read, before it
is called. Also a subscript whose getter returns a reference and whose
struct has no setter, assigned and passed `mut`, and a subscript read late
passed `mut` whose index another argument changes. Each expected outcome
is the compiler's (the pinned nightly), as `tests/sweep/operand-order/`
records it.
-/

namespace MojoGrimoireTest.Elab.LateStoreIndex

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- `S` prints the index its getter reads and gives its field; `D` prints
when it is destroyed; `G`'s getter returns a reference to its field, and
`G` has no setter; `V`'s getter returns a value, and `V` has no setter. -/
private def decls : List String := [
  "struct D(Movable):",
  "    var v: Int",
  "    def __init__(out self):",
  "        self.v = 0",
  "    def __del__(deinit self):",
  "        print(\"del D\")",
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
  "struct G(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(ref self, i: Int) -> ref[self] Int:",
  "        print(\"gget\", i)",
  "        return self.a",
  "struct V(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, i: Int) -> Int:",
  "        return self.a",
  "def p(x: Int) -> Int:",
  "    print(\"p\", x)",
  "    return x",
  "def f(d: D) -> Int:",
  "    print(\"f\")",
  "    return 0",
  "def bump(mut k: Int) -> Int:",
  "    k += 1",
  "    print(\"bump\", k)",
  "    return k",
  "def inc(mut x: Int, y: Int):",
  "    x += y",
  "def rlm(mut b: List[Int], mut a: Int):",
  "    a += 1",
  "    b.append(9)",
  "def main():",
  "    var d = D()",
  "    var n = 5",
  "    var t = S()"]

/-- Parses and runs the program of the declarations and the lines `ls`. -/
private def runOf (ls : List String) : Option Outcome :=
  (parse ("\n".intercalate (decls ++ ls))).toOption.map (run · 100000)

private def rejects (ls : List String) (c : CheckError → Bool) : Bool :=
  (runOf ls).any fun | .rejected ⟨_, e⟩ => c e | _ => false

-- The getter in the index destroys what it last uses before it is called,
-- once the value is evaluated, and again when the element is stored back.
#guard runOf ["    n[t[d.v]] = p(1)", "    print(n)"] ==
  some (.finished ["p 1", "del D", "sget 0", "1"])
#guard runOf ["    n[t[d.v]] += p(1)", "    print(n)"] ==
  some (.finished ["p 1", "sget 0", "del D", "sget 0", "6"])
#guard runOf ["    n[t[d.v]] += f(d)", "    print(n)"] ==
  some (.finished ["f", "sget 0", "del D", "sget 0", "5"])

-- What the store reads of the value lives until the store.
#guard runOf ["    n[t[d.v]] = d.v", "    print(n)"] ==
  some (.finished ["sget 0", "del D", "0"])
#guard runOf ["    n[f(d)] = d.v", "    print(n)"] ==
  some (.finished ["f", "del D", "0"])

-- A getter that returns a reference, with no setter, is assigned through
-- that reference, located before the value.
#guard runOf ["    var g = G()", "    var k = 0", "    g[bump(k)] = bump(k)", "    print(g.a, k)"] ==
  some (.finished ["del D", "bump 1", "gget 1", "bump 2", "2 2"])
#guard runOf ["    var g = G()", "    var r = 1", "    g[r] = g[r] + 1", "    print(g.a)"] ==
  some (.finished ["del D", "gget 1", "gget 1", "1"])

-- Passed `mut`, a getter that returns a value, or a reference that may not
-- change, gives a value that may not change.
#guard rejects ["    var v = V()", "    inc(v[0], 2)"] (· matches .immutablePlace _)
#guard rejects ["    imm(G())", "def imm(g: G):", "    inc(g[0], 2)"] (· matches .immutablePlace _)

-- A getter's index whose list another argument takes `mut` is invalidated.
#guard rejects ["    var xs: List[Int] = [0, 0]", "    rlm(xs, t[xs[0]])"]
  (· matches .invalidatedReference _)

end MojoGrimoireTest.Elab.LateStoreIndex
