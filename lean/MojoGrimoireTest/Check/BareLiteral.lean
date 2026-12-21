import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Driver.Main

/-!
Tests of a literal with no type expected that initializes a `var`: it is
built from its elements in their order once they are all evaluated, each
late getter called and each other element copied then, so a getter's
change invalidates a reference into a list among the elements after it,
not one before it. Each expected outcome is the compiler's (the pinned
nightly), as `tests/sweep/operand-order/` records it. The programs are
parsed from text, one line per string, after the shared declarations.
-/

namespace MojoGrimoireTest.Check.BareLiteral

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The getter of `MI` takes its index `ref`, and that of `M` takes a list
`mut` and appends to it; that of `GRI` returns a reference to its index;
`grow` appends to its list. -/
private def decls : List String := [
  "struct MI(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, ref i: Int) -> Int:",
  "        print(\"miget\", i)",
  "        return 0",
  "    def __setitem__(mut self, ref i: Int, v: Int):",
  "        self.a = v",
  "struct M(Movable):",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __getitem__(self, mut xs: List[Int]) -> Int:",
  "        xs.append(1)",
  "        print(\"get\", len(xs))",
  "        return 0",
  "    def __setitem__(mut self, mut xs: List[Int], v: Int):",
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
  "def grow(mut l: List[Int]) -> Int:",
  "    l.append(4)",
  "    return len(l)"]

/-- Runs the program of the declarations and a `main` with the variables
`m`, `gi`, `xs` and `mm`, the line `l` and a last `print`. -/
private def runOf (l : String) : Option Outcome :=
  (parse ("\n".intercalate (decls ++ ["def main():", "    var m = MI()", "    var gi = GRI()",
    "    var xs: List[Int] = [1, 2]", "    var mm = M()", "    " ++ l, "    print(\"end\")"]))).toOption.map
    (run · 100000)

/-- Whether the program of the line `l` is rejected as `invalidatedReference`. -/
private def invalidated (l : String) : Bool :=
  (runOf l).any (· matches .rejected ⟨_, .invalidatedReference _⟩)

-- A getter's change after the element that reads the list.
#guard runOf "var l = [m[xs[0]], mm[xs]]" == some (.finished ["miget 1", "get 3", "end"])
#guard runOf "var l = [m[gi[xs[0]]], mm[xs]]" ==
  some (.finished ["griget 1", "miget 1", "get 3", "end"])
#guard runOf "var l = [xs[0], mm[xs]]" == some (.finished ["get 3", "end"])
#guard runOf "var l = [[xs[0]], [mm[xs]]]" == some (.finished ["get 3", "end"])

-- A getter's change before an element that reads the list, and a change
-- made in its turn by a call.
#guard invalidated "var l = [mm[xs], xs[0]]"
#guard invalidated "var l = [mm[xs], m[xs[0]]]"
#guard invalidated "var l = [[mm[xs]], [xs[0]]]"
#guard invalidated "var l = [m[xs[0]], mm[xs], m[xs[1]]]"
#guard invalidated "var l = [m[gi[xs[0]]], grow(xs)]"

-- A getter that returns a reference: the reference is in use until its
-- literal is built, so a later getter's change invalidates it, but not one
-- made after an inner literal that holds it is built.
#guard invalidated "var l = [gi[xs[0]], mm[xs]]"
#guard invalidated "var l = [gi[xs[0]], 5, mm[xs]]"
#guard invalidated "var l = [[gi[xs[0]], mm[xs]]]"
#guard invalidated "print([gi[xs[0]], mm[xs]])"
#guard invalidated "var l = [mm[xs], gi[xs[0]]]"
#guard runOf "var l = [[gi[xs[0]]], [mm[xs]]]" == some (.finished ["griget 1", "get 3", "end"])
#guard runOf "var l = [[gi[xs[0]], 1], [mm[xs], 2]]" ==
  some (.finished ["griget 1", "get 3", "end"])
#guard runOf "var l = [gi[xs[0]] + 0, mm[xs]]" == some (.finished ["griget 1", "get 3", "end"])
#guard runOf "var l = [gi[xs[0]], gi[xs[1]]]" == some (.finished ["griget 1", "griget 2", "end"])

end MojoGrimoireTest.Check.BareLiteral
