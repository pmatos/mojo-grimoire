import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of `or` and `and` on structs, which give one of their operands, and of a value
that a returned reference replaces. Each expected outcome is the compiler's (the pinned
nightly), as `tests/sweep/ternary/either*.cases.json` and `tests/sweep/transfers/held.cases.json`
record it.
-/

namespace MojoGrimoireTest.Parse.EitherValues

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations before `main`: `T` prints its tests, its copies, its moves and its death. -/
private def pre : List String :=
  ["struct T(ImplicitlyCopyable, Boolable):", "    var n: Int",
   "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __init__(out self, *, copy: Self):", "        print(\"copy\", copy.n)",
   "        self.n = copy.n + 100",
   "    def __init__(out self, *, deinit move: Self):", "        self.n = move.n",
   "        print(\"move\", self.n)",
   "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
   "    def __bool__(self) -> Bool:", "        print(\"bool\", self.n)", "        return self.n > 2",
   "def get(ref t: T, k: Int) raises -> ref[t] T:", "    print(\"get\", k)",
   "    if k > 0:", "        raise Error(\"no\")", "    return t",
   "def main() raises:", "    var a = T(4)", "    var b = T(5)"]

/-- Parses and runs the program of `pre` whose `main` ends with `body`; a syntax error gives `none`. -/
private def runMain (body : List String) : Option Outcome :=
  match parse ("\n".intercalate (pre ++ body.map ("    " ++ ·))) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

-- A chosen variable is copied, or moved at its last use, and the other one dies.
#guard runMain ["var r = a or b", "print(r.n, a.n)"] ==
  some (.finished ["bool 4", "del 5", "copy 4", "104 4", "del 104", "del 4"])
#guard runMain ["var r = a and b", "print(r.n)"] ==
  some (.finished ["bool 4", "del 4", "move 5", "5", "del 5"])
-- A made operand moves once, and dies after its test when it is not the result.
#guard runMain ["var r = T(1) or T(6)", "print(r.n, a.n + b.n)"] ==
  some (.finished ["bool 1", "del 1", "move 6", "del 4", "del 5", "6 9", "del 6"])
-- What a call replaces stays when the call raises, and else dies before the copy.
#guard runMain ["var xs: List[T] = [b^]", "xs[0] = get(a, 0)", "print(xs[0].n)"] ==
  some (.finished ["move 5", "get 0", "del 5", "copy 4", "del 4", "104", "del 104"])
#guard runMain ["var xs: List[T] = [b^]", "try:", "    xs[0] = get(a, 1)", "except:", "    print(xs[0].n)"] ==
  some (.finished ["move 5", "get 1", "del 4", "5", "del 5"])

end MojoGrimoireTest.Parse.EitherValues
