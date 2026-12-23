import MojoGrimoireProofs.Soundness.StructValue
import MojoGrimoireProofs.Soundness.ScalarStore
import MojoGrimoireProofs.Soundness.ReadOnly

/-!
Reading a field of a struct parameter or a constructing receiver, and destroying the temporary that
a call made for a construction passed to a `read` parameter. A place
`x.f.g` follows the path of `x` in its cell and then the fields `[f, g]`.
Destroying a whole value in a program without destructors destroys its
fields in order and changes nothing. Destroying a temporary that holds a
whole value leaves its blank in the cell and changes nothing else.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The variable a place of fields starts from, and the path of its fields:
`x.f.g` gives `x` and `[f, g]`. Any other place gives none. -/
def fieldSteps : Place → Option (Name × List Step)
  | .var x => some (x, [])
  | .field q f => (fieldSteps q).map fun (x, steps) => (x, steps ++ [.field f])
  | _ => none

end MojoGrimoire.Soundness
