import MojoGrimoireProofs.Check.ElaborationStorage
import MojoGrimoire.Check.Fit
import MojoGrimoireProofs.Check.EnvCases

/-!
The checker reads a program's declarations, never its bodies, when it
decides whether a value is used by value, locates an operand, records
what an argument changes, or checks the
literal and `range` forms of a list. So each of these actions is the same
action under the elaborated program as under the source program, on every
state, with the same errors (#38).
-/

namespace MojoGrimoire.Check.SwapPreservation

open MojoGrimoire.Core MojoGrimoire.Elab DeclPreservation StoragePreservation

theorem heldTypes_eq (p : Program) : ∀ n t, heldTypes (elabProgram p) n t = heldTypes p n t
  | 0, _ => by unfold heldTypes; rfl
  | n + 1, t => by
    cases t with
    | struct s =>
      simp only [heldTypes, findStruct_eq]
      cases findStruct p s with
      | none => rfl
      | some sd => simp only [Option.map_some, Option.elim_some, elabStruct, heldTypes_eq p n]
    | list u => simpa only [heldTypes] using heldTypes_eq p n u
    | array u _ => simpa only [heldTypes] using heldTypes_eq p n u
    | _ => rfl

theorem unprovenMethod_eq (p : Program) (t : Ty) (m : Name) :
    unprovenMethod (elabProgram p) t m = unprovenMethod p t m := by
  have lacks (table : Bool) : lacksForMethod (elabProgram p) table m = lacksForMethod p table m := by
    funext u
    cases u with
    | struct s =>
      simp only [lacksForMethod, findStruct_eq]
      cases findStruct p s <;> rfl
    | _ => rfl
  have archetype (s : Name) : (findStruct (elabProgram p) s).any (·.archetype) = (findStruct p s).any (·.archetype) := by
    rw [findStruct_eq]
    cases findStruct p s <;> rfl
  simp only [unprovenMethod, heldTypes_eq, lacks, archetype]

theorem requireCopyable_eq (p : Program) (t : Ty) :
    requireCopyable (elabProgram p) t = requireCopyable p t := by
  simp only [requireCopyable, copyingOf_eq, unprovenMethod_eq]

end MojoGrimoire.Check.SwapPreservation
