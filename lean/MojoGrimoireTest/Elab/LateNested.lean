import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of subscripts read late passed `mut` whose base is itself read late
(#1582): an element of an element of an `Int` is a temporary whose
write-back reads its index again and then stores into its base through the
base's own temporary, which reads the base's index twice. Also the order of
the errors of such an argument, the references in its index that another
argument invalidates, a temporary in its index, and a subscript whose
getter returns a reference and whose struct has no setter. Each expected
outcome is the compiler's (the pinned nightly), as
`tests/sweep/operand-order/` records it.
-/

namespace MojoGrimoireTest.Elab.LateNested

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- `Z` prints the index its getter reads and gives 0; `inc` prints and
adds its second argument to its first; `str` takes a `String` `mut`. -/
private def decls : List String := [
  "struct Z(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, i: Int) -> Int:",
  "        print(\"zget\", i)",
  "        return 0",
  "    def __setitem__(mut self, i: Int, v: Int):",
  "        self.a = v",
  "struct G(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(ref self, i: Int) -> ref[self] Int:",
  "        print(\"gget\", i)",
  "        return self.a",
  "struct U(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 1",
  "    def __getitem__(self, k: String) -> Int:",
  "        print(\"get\", k)",
  "        return self.a",
  "    def __setitem__(mut self, k: String, v: Int):",
  "        print(\"set\", k, v)",
  "        self.a = v",
  "def inc(mut x: Int, y: Int):",
  "    print(\"inc\", x, y)",
  "    x += y",
  "def str(mut x: String, y: Int):",
  "    print(x, y)",
  "def rlm(mut b: List[Int], mut a: Int):",
  "    a += 1",
  "def main():",
  "    var n = 3",
  "    var z = Z()",
  "    var xs: List[Int] = [0, 0]"]

/-- Parses and runs the program of the declarations and the lines `ls`. -/
private def runOf (ls : List String) : Option Outcome :=
  (parse ("\n".intercalate (decls ++ ls))).toOption.map (run · 100000)

private def rejects (ls : List String) (c : CheckError → Bool) : Bool :=
  (runOf ls).any fun | .rejected ⟨_, e⟩ => c e | _ => false

-- The base of an element read late is read late too, and its write-back
-- goes through the base's temporary.
#guard runOf ["    inc(n[z[1]][z[2]], 5)", "    print(n)"] ==
  some (.finished ["zget 1", "zget 2", "inc 3 5", "zget 2", "zget 1", "zget 1", "8"])
#guard runOf ["    inc(n[z[1]][0], 5)", "    print(n)"] ==
  some (.finished ["zget 1", "inc 3 5", "zget 1", "zget 1", "8"])
#guard runOf ["    n[z[1]][z[2]][z[3]] = 9", "    print(n)"] ==
  some (.finished ["zget 3", "zget 1", "zget 2", "zget 2", "zget 1", "zget 1", "9"])

-- A literal in the index lives until the setter is done.
#guard runOf ["    var u = U()", "    inc(u[\"lit\"], 1)", "    print(u.a)"] ==
  some (.finished ["get lit", "inc 1 1", "set lit 2", "2"])

-- A getter that returns a reference, with no setter, is passed that reference.
#guard runOf ["    var g = G()", "    inc(g[0], 2)", "    print(g.a)"] ==
  some (.finished ["gget 0", "inc 0 2", "2"])

-- An index whose list another argument takes `mut` is invalidated.
#guard rejects ["    var u = U()", "    rlm(xs, n[xs[0]])"] (· matches .invalidatedReference _)

-- An unknown name in a later argument is reported first.
#guard rejects ["    var u = U()", "    str(u[\"a\"], nope)"] (· matches .unknownVariable _)
#guard rejects ["    imm(U())", "def imm(u: U):", "    inc(u[\"a\"], nope)"]
  (· matches .unknownVariable _)

end MojoGrimoireTest.Elab.LateNested
