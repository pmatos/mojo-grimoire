import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Fields that move at their last use (#1594, rule 3 of
`tests/sweep/transfers/README.md`): a field that is assigned again before it
is read moves where a copy of it would go, as a variable does. Each result is
the pinned compiler's.
-/

namespace MojoGrimoireTest.Elab.FieldMoves

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Parse

private def decls : List String := ["struct T(ImplicitlyCopyable, Movable):", "    var n: Int",
  "    def __init__(out self, n: Int):", "        self.n = n",
  "    def __init__(out self, *, copy: Self):", "        self.n = copy.n + 100", "        print(\"copy\", copy.n)",
  "    def __init__(out self, *, deinit move: Self):", "        self.n = move.n", "        print(\"move\", self.n)",
  "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
  "struct H(Movable):", "    var t: T", "    var u: T",
  "    def __init__(out self):", "        self.t = T(1)", "        self.u = T(2)",
  "def take(var t: T):", "    print(\"take\", t.n)"]

private def inMain (ls : List String) : Option Outcome :=
  (parse ("\n".intercalate (decls ++ "def main():" :: "    var h = H()" :: ls))).toOption.map (run · 100000)

private def prints (ls out : List String) : Bool := inMain ls == some (.finished out)

#guard prints ["    var b = h.t", "    h.t = T(3)", "    print(b.n, h.t.n, h.u.n)"]
  ["move 1", "1 3 2", "del 1", "del 3", "del 2"]
#guard prints ["    take(h.t)", "    h.t = T(3)", "    print(h.t.n, h.u.n)"]
  ["take 1", "del 1", "3 2", "del 3", "del 2"]
#guard prints ["    h.u = h.t", "    h.t = T(3)", "    print(h.t.n, h.u.n)"]
  ["del 2", "move 1", "3 1", "del 3", "del 1"]

-- A field that is read again is copied.
#guard prints ["    var b = h.t", "    print(b.n, h.t.n, h.u.n)"]
  ["copy 1", "101 1 2", "del 101", "del 1", "del 2"]

end MojoGrimoireTest.Elab.FieldMoves
