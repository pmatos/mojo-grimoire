import MojoGrimoire.Check.NumberCalls

/-!
The text of the functions of `std.bit` (#1906), in the language itself.

They are written as those of `std.math` are (`mathSource`), and each names the
function of numbers that reads the bits by its own name with a capital
letter.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- `next_power_of_two`. A power that the type does not hold is undefined, and
so is the shift by the whole width that stands for it here: the sign takes
the last bit of a type that has one. -/
def nextPowerSource : String := "
def F(val: T) -> T:
    var places = Log2_ceil(val)
    var power = T(1) << places
    if power < 0:
        return T(1) << (places + 1)
    return power
"

/-- The text of the function `g` of `std.bit`, if it is one. -/
def bitSource (g : Name) : Option String :=
  let body (e : String) (more := "") := some s!"def F(val: T{more}) -> T:\n    return {e}\n"
  match g with
  | "next_power_of_two" => some nextPowerSource
  | "rotate_bits_left" => body "Turn(val, shift)" ", shift: Int"
  | "rotate_bits_right" => body "Turn(val, -shift)" ", shift: Int"
  | g => if bitFunctions.contains g then body s!"{g.capitalize}(val)" else none

/-- The names that the texts here have for the functions of numbers
(`MojoGrimoire.Check.numberFunctions`). -/
def bitNames : List (Name × Name) := ("Turn", "turn") :: bitFunctionTable.map fun (g, _) => (g.capitalize, g)

end MojoGrimoire.Parse
