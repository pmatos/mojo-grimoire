import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Moves into a list element held by the source (#158). The pin-recorded
examples in `ownership/move_into_part_*` separate mutable call arguments
from direct assignments. These guards also check which place is blamed.
-/

namespace MojoGrimoireTest.Check.MoveIntoPart
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def result (body : List String) : Option Outcome :=
  let decls := ["struct A(Movable):", "    var xs: List[A]", "",
    "    def __init__(out self):", "        self.xs = List[A]()", "",
    "    def __deinit__(deinit self):", "        pass", "", "",
    "@fieldwise_init", "struct C(Movable):", "    var a: A", "    var b: A", "", "",
    "def main():"]
  (parseSubset ("\n".intercalate (decls ++ body.map ("    " ++ ·)))).toOption.map (run · 5000)

private def move (body : List String) : Option Outcome :=
  result (["var a = A()", "a.xs.append(A())"] ++ body)

private def conflict (p : Place) : Option Outcome :=
  some (.rejected ⟨"main", .argumentExclusivity p⟩)

-- The mutable argument of the move is the source, also through a
-- reference to the destination or when the source itself is a list.
#guard move ["a.xs[0] = a^"] == conflict (.var "a")
#guard move ["ref x = a.xs[0]", "x = a^"] == conflict (.var "a")
#guard move ["a.xs[0].xs = a.xs^"] == conflict (.field (.var "a") "xs")
#guard result ["var c = C(A(), A())", "c.a.xs.append(A())", "c.a.xs[0] = c.a^"] ==
  conflict (.field (.var "c") "a")

-- The type phase checks the destination first. The conflict wins over
-- later type errors and any flow or instantiation error.
#guard move ["a.xs[missing] = a^"] == some (.rejected ⟨"main", .unknownVariable "missing"⟩)
#guard move ["a.xs[0] = a^", "print(missing)"] == conflict (.var "a")
#guard move ["var i: Int", "a.xs[i] = a^"] == conflict (.var "a")
#guard move ["var b = a^", "a.xs[0] = a^"] == conflict (.var "a")
#guard move ["return", "a.xs[0] = a^"] == conflict (.var "a")
#guard move ["var v: Array[Int, 1] = [1]", "print(v[1])", "a.xs[0] = a^"] ==
  conflict (.var "a")

-- No such conflict for the same place, a separate value or a sibling.
#guard move ["a = a^", "print(len(a.xs))"] == some (.finished ["1"])
#guard move ["var b = A()", "a.xs[0] = b^", "print(len(a.xs))"] == some (.finished ["1"])
#guard result ["var c = C(A(), A())", "c.a.xs.append(A())", "c.a.xs[0] = c.b^",
  "c.b = A()", "print(len(c.a.xs))"] == some (.finished ["1"])

end MojoGrimoireTest.Check.MoveIntoPart
