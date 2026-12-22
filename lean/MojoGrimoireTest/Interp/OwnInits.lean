import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of a type's own copy and move initializers (#1594): the keyword-only
`copy` and `move` parameters, a copy running the copy initializer, a move
at a last use or a transfer running the move initializer, and a type with
no copy initializer of its own copying bits at a last use. Each expected
output is the pinned compiler's; the probes under `tests/sweep/transfers/`
(`cm_`, `cc_`, `cv_`, `rc_`) hold many more.
-/

namespace MojoGrimoireTest.Interp.OwnInits

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program whose lines are `ls`; a syntax error gives
`none`. -/
private def runLines (ls : List String) : Option Outcome :=
  match parse ("\n".intercalate ls) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The struct `T` with an `Int` field, a constructor, a destructor that
prints, and the initializers `inits`, then `main` with the body `body`. -/
private def withT (inits body : List String) : List String :=
  ["struct T(ImplicitlyCopyable):", "    var n: Int",
    "    def __init__(out self, n: Int):", "        self.n = n"] ++
  inits.map ("    " ++ ·) ++
  ["    def __deinit__(deinit self):", "        print(\"del\", self.n)", "",
    "def main():"] ++ body.map ("    " ++ ·)

private def copyInit : List String :=
  ["def __init__(out self, *, copy: Self):", "    self.n = copy.n + 10",
    "    print(\"copy\", copy.n)"]

private def moveInit : List String :=
  ["def __init__(out self, *, deinit move: Self):", "    self.n = move.n",
    "    print(\"move\", move.n)"]

-- A last use moves: the move initializer runs, and only the new value dies.
#guard runLines (withT (copyInit ++ moveInit)
    ["var x = T(1)", "print(\"go\")", "var y = x", "print(\"in\", y.n)", "print(\"end\")"]) ==
  some (.finished ["go", "move 1", "in 1", "del 1", "end"])

-- A use after the binding copies, and both values die.
#guard runLines (withT (copyInit ++ moveInit)
    ["var x = T(1)", "var y = x", "print(x.n, y.n)"]) ==
  some (.finished ["copy 1", "1 11", "del 11", "del 1"])

-- A transfer runs the move initializer.
#guard runLines (withT (copyInit ++ moveInit)
    ["var x = T(1)", "var y = x^", "print(y.n)"]) ==
  some (.finished ["move 1", "1", "del 1"])

-- With a copy initializer only, a last use still moves, by the move Mojo
-- synthesizes, which prints nothing.
#guard runLines (withT copyInit ["var x = T(1)", "var y = x", "print(y.n)"]) ==
  some (.finished ["1", "del 1"])

-- With a move initializer only, a last use copies the bits silently.
#guard runLines (withT moveInit ["var x = T(1)", "var y = x", "print(y.n)"]) ==
  some (.finished ["del 1", "1", "del 1"])

-- Another keyword-only parameter makes an initializer like any other
-- (#1740).
#guard runLines (withT ["def __init__(out self, *, other: Self):", "    self.n = other.n"]
    ["print(1)"]) == some (.finished ["1"])

end MojoGrimoireTest.Interp.OwnInits
