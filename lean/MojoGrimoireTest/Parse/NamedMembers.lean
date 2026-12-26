import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Operators, constructors and copies called by their names (#1284, #1331,
#1459). The programs are among those of `tests/sweep/named-operators/`.
-/

namespace MojoGrimoireTest.Parse.NamedMembers

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The outcome of `main` with the lines `body`, after a struct `Q` and a function
`num` that prints its argument. -/
private def outcome (body : List String) : Option Outcome :=
  (parseSubset ("\n".intercalate
    (["@fieldwise_init", "struct Q(Copyable):", "    var n: Int",
      "def num(n: Int) -> Int:", "    print(\"num\", n)", "    return n", "def main():"] ++
      body.map ("    " ++ ·)))).toOption.map (run · 100000)

#guard outcome ["var x = 7", "print(x.__add__(2), x.__rsub__(2), x.__neg__(), x.__eq__(7))"] ==
  some (.finished ["9 -5 -7 True"])
#guard outcome ["var x = 7", "x.__iadd__(2)", "print(x)"] == some (.finished ["9"])
#guard outcome ["print(num(4).__add__(num(3)))"] == some (.finished ["num 4", "num 3", "7"])
#guard outcome ["print((4.5).__add__(3), 4 .__add__(3), True.__and__(False))"] == some (.finished ["7.5 7 False"])
#guard outcome ["print(Int.__sub__(9, 5), UInt8.__add__(250, 10), String.upper(\"abc\"))"] ==
  some (.finished ["4 4 ABC"])
#guard outcome ["var x = 7", "print(x.__add__(\"a\"))"] matches some (.rejected ⟨_, .typeMismatch ..⟩)

-- A method of a generic type is called through the type, with its arguments or without.
#guard outcome ["var o = Optional(3)", "print(Optional.value(o), Optional[Int].value(o))"] == some (.finished ["3 3"])
#guard outcome ["var xs: List[Int] = [1, 2]", "List.append(xs, 3)", "print(xs)"] == some (.finished ["[1, 2, 3]"])
#guard outcome ["var xs = [1, 2]", "print(Optional.value(xs))"] matches some (.rejected ⟨_, .typeMismatch ..⟩)

#guard outcome ["print(num(4).__rsub__(num(3)))"] == some (.finished ["num 4", "num 3", "-1"])

-- A literal has few of the functions, and a method named on a type takes its values only.
#guard outcome ["print((3).__int__(), (0).__bool__(), (2.5).__float__())"] == some (.finished ["3 False 2.5"])
#guard outcome ["print((3).__abs__())"] matches some (.rejected ⟨_, .unknownAttribute ..⟩)
#guard outcome ["print(Int.__add__(True, 5))"] matches some (.rejected ⟨_, .typeMismatch ..⟩)
#guard outcome ["print(Int.__add__(5, True))"] matches some (.rejected ⟨_, .typeMismatch ..⟩)
#guard outcome ["print(Int.__foo__(True))"] matches some (.rejected ⟨_, .unknownAttribute ..⟩)
#guard outcome ["var x: UInt8 = 7", "var y: UInt8 = 2", "x.__ipow__(y)"] matches some (.rejected ⟨_, .typeMismatch ..⟩)
#guard outcome ["var x = 3", "x.__ipow__(2.0)"] matches some (.rejected ⟨_, .violatedConstraint ..⟩)

-- A constructor called by name makes a new value, and a copy is one.
#guard outcome ["var p = Q(3)", "var q = p.__init__(4)", "print(p.n, q.n)"] == some (.finished ["3 4"])
#guard outcome ["var p = Q(3)", "var q = Q.copy(p)", "q.n = 5", "print(p.n, q.n)"] == some (.finished ["3 5"])

end MojoGrimoireTest.Parse.NamedMembers
