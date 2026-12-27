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

theorem boundNames_eq (p : Program) : ∀ n ks, boundNames (elabProgram p) n ks = boundNames p n ks
  | 0, _ => by unfold boundNames; rfl
  | n + 1, ks => by
    simp only [boundNames, findStruct_eq]
    congr 2
    funext k
    cases findStruct p k with
    | none => rfl
    | some sd => simp only [Option.map_some, elabStruct, boundNames_eq p n]

/-- Elaboration keeps the traits that a struct names, and so what they give it. -/
theorem givesBound_eq (p q : Program) (sd : StructDecl) (k : Name) :
    givesBound (elabProgram p) (elabStruct q sd) k = givesBound p sd k := by
  have length : (elabProgram p).structs.length = p.structs.length := List.length_map _
  simp only [givesBound, length, boundNames_eq]
  rfl

theorem conformsTo_struct (p : Program) (s k : Name) :
    conformsTo (elabProgram p) (.struct s) k = conformsTo p (.struct s) k := by
  have error : errorTy (elabProgram p) = errorTy p := by
    simp only [errorTy, findStruct_eq, Option.isSome_map]
  have meets (k : Name) : conformsTo.meets (elabProgram p) (.struct s) k = conformsTo.meets p (.struct s) k := by
    simp only [conformsTo.meets, findStruct_eq, error]
    cases findStruct p s with
    | none => rfl
    | some sd =>
      simp only [Option.map_some, givesBound_eq]
      rfl
  simp only [conformsTo, meets, funext meets]

/-- Elaboration keeps the bounds that a struct does not have. -/
theorem lacksBound_struct (p : Program) (s k : Name) :
    lacksBound (elabProgram p) (.struct s) k = lacksBound p (.struct s) k := by
  simp only [lacksBound, findStruct_eq, conformsTo_struct]
  cases findStruct p s with
  | none => rfl
  | some sd =>
    simp only [Option.map_some, givesBound_eq]
    rfl

theorem unprovenMethod_eq (p : Program) (t : Ty) (m : Name) :
    unprovenMethod (elabProgram p) t m = unprovenMethod p t m := by
  have lacks (table : Bool) : lacksForMethod (elabProgram p) table m = lacksForMethod p table m := by
    funext u
    cases u with
    | struct s =>
      simp only [lacksForMethod, findStruct_eq, lacksBound_struct]
      cases findStruct p s <;> rfl
    | _ => rfl
  have archetype (s : Name) : (findStruct (elabProgram p) s).any (·.archetype) = (findStruct p s).any (·.archetype) := by
    rw [findStruct_eq]
    cases findStruct p s <;> rfl
  simp only [unprovenMethod, heldTypes_eq, lacks, archetype]

theorem lacksEvidence_eq (p : Program) (t : Ty) (m : Name) (n : Nat) :
    lacksEvidence (elabProgram p) t m n = lacksEvidence p t m n := by
  simp only [lacksEvidence, heldTypes_eq]
  congr 1
  funext k
  congr 1
  funext u
  cases u with
  | struct a =>
    simp only [lacksBound_struct, findStruct_eq]
    cases findStruct p a <;> rfl
  | _ => rfl

theorem requireCopyable_eq (p : Program) (t : Ty) :
    requireCopyable (elabProgram p) t = requireCopyable p t := by
  simp only [requireCopyable, copyingOf_eq, unprovenMethod_eq, lacksEvidence_eq]

end MojoGrimoire.Check.SwapPreservation
