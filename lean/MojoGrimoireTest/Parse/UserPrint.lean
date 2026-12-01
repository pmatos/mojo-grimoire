import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of a struct or a function of the program named `print` (#244): it
hides the standard library's `print`, as one named `range` hides `range`
(#176), so that `print(…)` on a line of its own calls it, in inference,
the checker and the check of the constructs outside the subset alike. A
variable or a parameter named `print` hides the program's own in turn.
Each expected result is the pinned nightly's, 1.3.0.dev2026111905.
-/

namespace MojoGrimoireTest.Parse.UserPrint

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- How the driver reads the program whose lines are `ls`. -/
private def readLines (ls : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate ls)

/-- Whether the program whose lines are `ls` is outside the subset as a
string literal outside `print`, at the line `n`. -/
private def outsideAt (ls : List String) (n : Nat) : Bool :=
  match readLines ls with
  | .error e => e == .outside ⟨n, outsideString⟩
  | .ok _ => false

/-- The outcome of a run of the program whose lines are `ls`, once read as
the driver reads it; `none` when it is not read. -/
private def runLines (ls : List String) : Option Outcome :=
  match readLines ls with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- A function `print` whose parameters are `params` and whose body is
`pass`, on lines 1 and 2, then `main`, on line 3, whose body is `body`,
from line 4. -/
private def withPrint (params : String) (body : List String) : List String :=
  [s!"def print({params}):", "    pass", "def main():"] ++ body.map ("    " ++ ·)

/-- Whether `main`, whose body is `body`, is rejected as `e`, with a
function `print` whose parameters are `params`. -/
private def rejects (params : String) (body : List String) (e : CheckError) : Bool :=
  runLines (withPrint params body) == some (.rejected ⟨"main", e⟩)

-- The program's function runs, and prints nothing.
#guard runLines (withPrint "x: Int" ["print(1)"]) == some (.finished [])
#guard runLines (withPrint "a: Int, b: Bool" ["print(1, True)"]) == some (.finished [])
#guard runLines ["def print(x: Int) -> Int:", "    return x + 1", "def main():",
  "    print(1)"] == some (.finished [])
-- It is found wherever it is declared, also from a method.
#guard runLines ["def main():", "    print(1)", "def print(x: Int):",
  "    var xs: List[Int] = [1]", "    var y = xs[x]"] == some (.failed .indexOutOfBounds [])
#guard runLines ["struct S(Movable):", "    var n: Int", "    def __init__(out self, n: Int):",
  "        self.n = n", "    def show(self):", "        print(self.n)",
  "def print(x: Int):", "    var xs: List[Int] = [1]", "    var y = xs[x]", "def main():",
  "    var s = S(0)", "    s.show()", "    s = S(7)", "    s.show()"] ==
  some (.failed .indexOutOfBounds [])
-- A struct named `print` is constructed.
#guard runLines ["@fieldwise_init", "struct print(Copyable):", "    var x: Int", "def main():",
  "    print(1)", "    var p = print(2)", "    print(p.x)"] == some (.finished [])

-- A call that does not fit it is rejected as any other call.
#guard rejects "x: Int, y: Int" ["print(1)"] (.arityMismatch "print" 2 1)
#guard rejects "x: Int" ["print()"] (.arityMismatch "print" 1 0)
#guard rejects "x: Int" ["print(1, 2)"] (.arityMismatch "print" 1 2)
#guard rejects "" ["print(1)"] (.arityMismatch "print" 0 1)
#guard rejects "x: Bool" ["print(1)"] (.typeMismatch .bool .int)
#guard rejects "x: Int" ["var xs: List[Int] = [1]", "print(xs)"] (.typeMismatch .int (.list .int))
#guard runLines ["def print(mut x: Int):", "    x += 1", "def g(x: Int):", "    print(x)",
  "def main():", "    g(1)"] == some (.rejected ⟨"g", .immutablePlace (.var "x")⟩)

-- Its string arguments are outside the subset, as those of any call.
#guard outsideAt (withPrint "x: Int" ["print(\"hi\")"]) 4
#guard outsideAt ["@fieldwise_init", "struct print(Copyable):", "    var x: Int", "def main():",
  "    print(1, \"a\")"] 5

-- A variable or a parameter named `print` hides the program's function
-- after its declaration in its block: the call is the variable's.
#guard rejects "x: Int" ["print(1)", "var print = 2", "print(1)"] (.missingMethod .int "__call__")
#guard runLines ["def print(x: Int):", "    pass", "def g(print: Int):", "    print(1)",
  "def main():", "    g(2)"] == some (.rejected ⟨"g", .missingMethod .int "__call__"⟩)

-- With no struct and no function named `print`, the statement prints,
-- and a method named `print` hides nothing.
#guard runLines ["def main():", "    print(1, \"a\")"] == some (.finished ["1 a"])
#guard runLines ["struct S(Movable):", "    var n: Int", "    def __init__(out self, n: Int):",
  "        self.n = n", "    def print(self):", "        print(self.n)", "def main():",
  "    var s = S(3)", "    s.print()"] == some (.finished ["3"])

end MojoGrimoireTest.Parse.UserPrint
