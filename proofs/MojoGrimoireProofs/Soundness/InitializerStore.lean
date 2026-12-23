import MojoGrimoireProofs.Soundness.InitializerFrame
import MojoGrimoireProofs.Soundness.RefWrite
import MojoGrimoireProofs.Soundness.ScalarLocals

/-!
Scalar assignments during construction. The store can grow while the
assigned expression runs, and its effects may include an earlier write
to the same parameter. The old value to destroy is the one present
after evaluating the expression.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program} {ps : List Param} {rest : Env} {store new : Array Value}

/-- Installing the same receiver on both sides preserves the relation
between a store and its scalar overwrites. -/
theorem Overwrites.setReceiver (grown : Overwrites rest store new) (loc : Nat) (w : Value) :
    Overwrites rest (store.setIfInBounds loc w) (new.setIfInBounds loc w) := by
  refine ⟨by simpa using grown.size, fun i lt => ?_⟩
  simp only [Array.size_setIfInBounds] at lt
  by_cases same : loc = i
  · subst i
    exact .inl (by rw [Array.getElem?_setIfInBounds_self_of_lt (Nat.lt_of_lt_of_le lt grown.size),
      Array.getElem?_setIfInBounds_self_of_lt lt])
  · rw [Array.getElem?_setIfInBounds_ne same, Array.getElem?_setIfInBounds_ne same]
    exact grown.changes i lt

end MojoGrimoire.Soundness
