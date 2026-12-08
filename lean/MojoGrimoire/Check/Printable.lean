import MojoGrimoire.Check.Errors

/-!
Which types `print` can write: an `Int`, a `Bool`, or a list or an array
of values it can write, nested ones included.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether `print` can write a value of type `t`: an `Int`, a `Bool`, or a
list or an array of values it can write. -/
def printable : Ty → Bool
  | .int | .bool => true
  | .list t | .array t _ => printable t
  | _ => false

end MojoGrimoire.Check
