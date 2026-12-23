import MojoGrimoireProofs.Soundness.ScalarAssignCheck
import MojoGrimoireProofs.Soundness.ScalarPrintCheck
import MojoGrimoireProofs.Soundness.ListDeclCheck
import MojoGrimoireProofs.Soundness.ScalarLocals
import MojoGrimoireProofs.Soundness.RefPush

/-!
A `ref r = y` binding of the fragment binds a fresh name of the
function's references to a variable `y`, no list variable and no struct
parameter, that is in scope: a scalar local or parameter, or a reference
bound earlier. The checker adds `r` as a reference whose origin is the
variable that `y` resolves to, and the run binds it there. Neither
changes a cell, and the frame keeps its shape.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check ScalarCheck ScalarStmtCheck
open MojoGrimoire.Check.RefFacts MojoGrimoire.Check.TypeCleanup MojoGrimoire.Check.CallInput
  MojoGrimoire.Check.RootCleanup

/-- A variable of the frame that no list variable and no struct parameter
names has type `Int` or `Bool`, whether or not it is a reference. -/
theorem LocalVars.scalarTy {L R : List Name} {P : List (Name × Ty)} {vars : List VarState}
    (h : LocalVars L R P vars) {v : VarState} (mem : v ∈ vars) (out : v.name ∉ L)
    (notP : P.lookup v.name = none) : v.ty = .int ∨ v.ty = .bool := by
  rcases h v mem with ⟨-, -, ⟨-, ⟨-, ty⟩ | ⟨inL, -⟩⟩ | ⟨named, -⟩⟩ | ⟨-, -, -, ty, -⟩
  · exact ty
  · exact absurd inL out
  · rw [notP] at named
    cases named
  · exact ty

end MojoGrimoire.Soundness
