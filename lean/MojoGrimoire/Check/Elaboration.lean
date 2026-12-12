import MojoGrimoire.Check.Instantiate
import MojoGrimoire.Elab.Source

/-!
The checker takes source terms through their single elaboration and
directly rechecks explicit terms at the output of that phase (#38, #459).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core MojoGrimoire.Elab

/-- Accepts or rejects source with the executable checker. On success it
returns the elaboration used by instantiation. -/
def checkSource (p : SourceProgram) : Except Rejection ElaboratedProgram :=
  (checkedElaboration p.core).map (⟨·⟩)

/-- Runs all three tiers on explicit terms. Type and flow see the ownership
operations in these terms, and instantiation uses the drops already present. -/
def checkElaborated (ir : ElaboratedProgram) : Except Rejection Unit :=
  checkWithBodies ir.core (Thunk.pure ir.core)

/-- The typed source entry returns the same verdict as the source checker,
and the exact single elaboration on success. -/
theorem checkSource_eq (p : SourceProgram) :
    checkSource p = (checkProgram p.core).map (fun _ => elaborateSource p) := by
  rw [checkSource, checkedElaboration_eq]
  cases checkProgram p.core <;> rfl

/-- Elaborating bodies preserves the destructor selected for every type. -/
theorem destructorOf_elabProgram (p : Program) (t : Ty) :
    destructorOf (elabProgram p) t = destructorOf p t := by
  induction t using Ty.ind with
  | struct n =>
    have h : findStruct (elabProgram p) n = (findStruct p n).map (elabStruct p) := by
      simp [findStruct, elabProgram, Function.comp_def, elabStruct]
    simp only [destructorOf, h]
    cases findStruct p n with
    | none => rfl
    | some sd => simp [elabStruct]
  | list _ ih | array _ _ ih => exact ih
  | int | bool | str | noneType | unknown | fn _ _ _ _ _ => rfl

/-- Elaboration preserves the synthesized destructor bodies, including
the order in which they invoke their fields' destructors. -/
theorem synthesizedDestructors_elabProgram (p : Program) :
    synthesizedDestructors (elabProgram p) = synthesizedDestructors p := by
  have hs : (elabProgram p).structs = p.structs.map (elabStruct p) := rfl
  simp only [synthesizedDestructors, hs, List.filterMap_map, Function.comp_def, elabStruct,
    Option.isSome_map, destructorOf_elabProgram]

/-- For every source program and either index policy, instantiation of its
explicit result agrees with the source instantiation tier. This includes
rejection locations and destructor call order. -/
theorem checkInstBodies_elaborateSource (p : SourceProgram) (strict : Bool) :
    checkInstBodies (elaborateSource p).core (elaborateSource p).core strict =
      checkInst p.core strict := by
  simp only [elaborateSource, checkInst, checkInstBodies, synthesizedDestructors_elabProgram]

/-- When elaboration preserves all terms, checking the explicit result gives
the same verdict as checking source. Fragments can establish this by proving
that none of their values require inserted ownership operations. -/
theorem checkElaborated_of_fixed (p : SourceProgram) (h : (elaborateSource p).core = p.core) :
    checkElaborated (elaborateSource p) = checkProgram p.core := by
  change elabProgram p.core = p.core at h
  change checkWithBodies (elabProgram p.core) (Thunk.pure (elabProgram p.core)) =
    checkWithBodies p.core (Thunk.mk fun _ => elabProgram p.core)
  rw [h]
  rfl

end MojoGrimoire.Check
