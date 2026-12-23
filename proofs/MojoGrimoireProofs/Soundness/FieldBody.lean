import MojoGrimoireProofs.Soundness.ScalarEval
import MojoGrimoireProofs.Soundness.ScalarCheckOperand
import MojoGrimoireProofs.Soundness.FieldPermissions
import MojoGrimoireProofs.Check.InitializerAssign
import MojoGrimoireProofs.Soundness.ScalarAssignCheck
import MojoGrimoireProofs.Soundness.StructArgCheck
import MojoGrimoireProofs.Soundness.InitializerFrame
import MojoGrimoireProofs.Soundness.ListStore
import MojoGrimoireProofs.Soundness.StructReadCheck
import MojoGrimoireProofs.Soundness.StructEffect
import MojoGrimoireProofs.Soundness.ScalarControlEffect

/-!
Direct field assignments in a function with borrowed parameters.
Permission comes from checking the target. Evaluation of the right-hand
side can change the store, including the target, before the final write.
The block uses the same permissions for both steps.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program} {s out : Check.State} {fd : FunDecl} {m : Machine} {env : Env}
  {allowed : List Ref} {fuel : Nat} {v : VarState} {p : Place} {t : Ty}

/-- A field write can alter the record of touched paths. With the
starting variable complete, it preserves all the facts needed for
the resulting frame. -/
theorem fieldRecordsWeaker {vars : List VarState} {path : Path}
    (found : vars.find? (·.name == v.name) = some v) (full : v.uninit = []) :
    ScalarWeaker vars (setVar.go (receiverAssigned prog v path) vars) := by
  obtain ⟨before, after, next, old, updated, name, ty, access, ready, held⟩ :=
    directField_records (prog := prog) (path := path) found full
  rw [updated, old]
  clear old updated found
  induction before with
  | nil =>
    exact .cons ⟨name, ty, access, by rw [full, ready]; exact id, by simp [held]⟩ (.refl after)
  | cons u rest ih => exact .cons ⟨rfl, rfl, rfl, id, id⟩ ih

/-- A direct place remains a source at the same type after a change
to the initialization information of variables. -/
theorem FieldSource.weaken {a vars after} (h : FieldSource prog vars a v t)
    (less : ScalarWeaker vars after) : ∃ w, FieldSource prog after a w t := by
  cases h with
  | @place q v steps _ path found access source typed =>
    obtain ⟨w, seen, ty, same⟩ := less.aligned.find _ _ found
    have name := eq_of_beq (List.find?_some (p := fun u : VarState => u.name == v.name) seen)
    refine ⟨w, .place (steps := steps) (by rwa [name]) (by rwa [name]) (same ▸ access) ?_ ?_⟩
    · rwa [ty, same]
    · rwa [ty]

/-- The permission set and smaller fuel bound for expressions within
a body whose mutable parameters may point into struct cells. -/
def EvalContext.borrowed (accepted : checkProgram prog = .ok ()) (allowed : List Ref) (fuel : Nat) :
    EvalContext prog :=
  ⟨true, allowed, (· ≤ fuel), fun prior le => Nat.le_trans le prior, fun _ => accepted⟩

end MojoGrimoire.Soundness
