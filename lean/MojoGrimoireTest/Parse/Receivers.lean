import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
The `out` parameter of an initializer and the `deinit` one of a destructor, under any
name and at any place, and `out` results with no type (#1599). The programs are among those
of `tests/sweep/members-places/`, whose names start with `on_`.
-/

namespace MojoGrimoireTest.Parse.Receivers

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The parameters of an initializer after `receiverFirst`, and its markers. -/
private def first (m : Markers) (ps : List Param) : List Name × Markers :=
  let (ps, m, _) := receiverFirst .out m ps
  (ps.map (·.name), m)

private def made (x : Name) : Param := ⟨.out, x, .struct "A"⟩
private def int (x : Name) : Param := ⟨.read, x, .int⟩

#guard first {} [made "self", int "n"] == (["self", "n"], {})
#guard first { slash := some 1 } [int "n", made "t", int "k"] == (["self", "n", "k"], { slash := some 2 })
#guard first { star := some 1 } [int "n", int "k", made "t"] == (["self", "n", "k"], { star := some 2 })
#guard first { star := some 1 } [made "t", int "k"] == (["self", "k"], { star := some 1 })
-- Another parameter may be called `self`, but not like the new value.
#guard first {} [made "t", int "self"] == (["self", "self__name"], {})
-- Two parameters of one name keep one, which is `duplicate`.
#guard first {} [made "t", int "t"] == (["self", "self"], {})

/-- The outcome of `A(7).show()`, where `A` has the initializer and the other
methods `ls`. -/
private def outcome (ls : List String) : Option Outcome :=
  let head := ["struct A:", "    var n: Int", "    def show(self):", "        print(self.n)"]
  (parseSubset ("\n".intercalate (head ++ ls.map ("    " ++ ·) ++ ["def main():", "    A(7).show()"]))).toOption.map
    (run · 100000)

#guard outcome ["def __init__(n: Int, out t: Self):", "    t.n = n"] == some (.finished ["7"])
#guard outcome ["def __init__(out t, n: Int):", "    var self = n + 1", "    t.n = self"] == some (.finished ["8"])
#guard outcome ["def __init__(out t: Self, n: Int):", "    self.n = n"] matches some (.rejected ⟨_, .unknownVariable _⟩)
#guard outcome ["def __init__(n: Int, out n: Self):", "    n.n = 1"] matches some (.rejected ⟨_, .duplicate _⟩)
#guard outcome ["def __init__(out t: Self, n: Int):", "    t.n = n", "def __deinit__(deinit a):", "    print(\"del\", a.n)"] ==
  some (.finished ["7", "del 7"])
#guard outcome ["def __init__(out self, n: Int):", "    self.n = n", "    A.go(n)", "@staticmethod",
  "def go(n: Int, out r):", "    r = None", "    print(\"go\", n)"] == some (.finished ["go 7", "7"])

end MojoGrimoireTest.Parse.Receivers
