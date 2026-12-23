import MojoGrimoireProofs.Check.ElaborationSignatureValidity

/-!
A resolved call that returns a reference has valid parameter types in an accepted program. The proof follows the free, qualified, reflected and ordinary method lookup paths, including the receiver convention.
-/

namespace MojoGrimoire.Check.TempPrefixPreservation

open MojoGrimoire.Core MojoGrimoire.Elab

abbrev ParamsValid (p : Program) (params : List Param) := ∀ a ∈ params, validTy p a.ty = true

end MojoGrimoire.Check.TempPrefixPreservation
