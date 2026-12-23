import MojoGrimoireProofs.Check.InitializerEntry
import MojoGrimoireProofs.Soundness.StructFragment
import MojoGrimoireProofs.Soundness.StructReadCheck

/-!
The field reads of the struct fragment, seen by the checker and by the
run. The fragment types a place of fields by the fields that each struct
declares (`pathTy`); the checker types it the same way (`typeOfPath`), and
the run follows the path of its fields (`FieldPath`) from its variable.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The selected constructor takes the owned fields or all the explicit
parameters after the receiver. Neither signature returns a reference. -/
theorem constructSig {prog : Program} {f : Name} (cons : constructs prog f = true) :
    ∃ sd, findStruct prog f = some sd ∧
      ((sd.init = none ∧
        callSig prog f = .ok ⟨none, sd.fields.map fun (x, t) => ⟨.owned, x, t⟩, .struct f, none, false⟩) ∨
      ∃ fd, sd.init = some fd ∧ initializerEligible prog sd fd = true ∧
        callSig prog f = .ok ⟨none, fd.params.tail, .struct f, none, false⟩) := by
  simp only [constructs, Bool.and_eq_true, Option.any_eq_true] at cons
  obtain ⟨-, sd, found, _, parts⟩ := cons
  refine ⟨sd, found, ?_⟩
  cases init : sd.init with
  | none =>
    rw [init] at parts
    exact .inl ⟨rfl, Check.callSig_fieldwise found init (Bool.and_eq_true_iff.mp parts).1⟩
  | some fd =>
    rw [init] at parts
    have eligible : initializerEligible prog sd fd = true := parts
    have signature := (initializerEligible_parts eligible).2.1
    rw [(Check.findStruct_some found).2] at signature
    exact .inr ⟨fd, rfl, eligible, Check.callSig_initializer found init signature⟩

/-- The fragment and the checker give a place of fields the same type. -/
theorem typeOfPath_of_pathTy {prog : Program} {t : Ty} : ∀ {p : Place} {u : Ty},
    pathTy prog t p = some u → typeOfPath prog t p = some u
  | .var _, u, h => h
  | .field q f, u, h => by
    simp only [pathTy] at h
    split at h
    · rename_i s hq
      have hq' := typeOfPath_of_pathTy hq
      simp only [typeOfPath, hq', Option.bind_some]
      cases found : findStruct prog s with
      | none => simp [found] at h
      | some sd =>
        simp only [found, Option.bind_some] at h
        rw [Check.fieldOf_found found h]
        rfl
    · cases h
  | .index .., _, h | .transferred _, _, h => by simp [pathTy] at h

end MojoGrimoire.Soundness
