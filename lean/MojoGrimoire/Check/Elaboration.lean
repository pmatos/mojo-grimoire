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
operations in these terms, and instantiation uses the drops already present.
A variable moved out at its last use is read as the transfer it is
(`unmoveProgram`, #1594). -/
def checkElaborated (ir : ElaboratedProgram) : Except Rejection Unit :=
  checkWithBodies (unmoveProgram ir.core) (Thunk.pure (unmoveProgram ir.core))

/-- The typed source entry returns the same verdict as the source checker,
and the exact single elaboration on success. -/
theorem checkSource_eq (p : SourceProgram) :
    checkSource p = (checkProgram p.core).map (fun _ => elaborateSource p) := by
  rw [checkSource, checkedElaboration_eq]
  cases checkProgram p.core <;> rfl

namespace DeclPreservation

/-- The selected struct is the elaboration of the exact source declaration. -/
theorem findStruct_eq (p : Program) (s : Name) :
    findStruct (elabProgram p) s = (findStruct p s).map (elabStruct p) := by
  simp [findStruct, elabProgram, Function.comp_def, elabStruct]
  split
  · cases p.structs.find? (fun sd => sd.name == baseName s) with
    | none => rfl
    | some sd =>
      cases hf : sd.fieldwiseInit <;> cases hi : sd.init <;>
        simp [elabStruct, hf, hi, guard] <;> rfl
  · rfl

theorem copyingOf_eq (p : Program) (t : Ty) : copyingOf (elabProgram p) t = copyingOf p t := by
  induction t using Ty.ind with
  | struct s => simp [copyingOf, dataStruct, errorTy, findStruct_eq]; cases findStruct p s <;> rfl
  | list _ ih | array _ _ ih => simp [copyingOf, ih]
  | num _ | bool | str | string | noneType | unknown | listIter _ _ _ | fn _ _ _ _ _ => rfl

theorem equatable_eq (p : Program) (t : Ty) :
    equatable (elabProgram p) t = equatable p t := by
  induction t using Ty.ind with
  | struct s => simp only [equatable, findStruct_eq]; cases findStruct p s <;> rfl
  | list _ ih | array _ _ ih => simp only [equatable, ih]
  | num _ | bool | str | string | noneType | unknown | listIter _ _ _ | fn _ _ _ _ _ => rfl

/-- Elaboration preserves both nested comparisons and list iteration errors. -/
theorem equalityEvents_eq (p : Program) (m : Name) (t : Ty) :
    equalityEvents (elabProgram p) m t = equalityEvents p m t := by
  induction t using Ty.ind generalizing m <;> simp only [equalityEvents, *]

/-- Every derived equality operation keeps the same field requirements
and calls the same methods in instantiation order. -/
theorem derivedEqualities_eq (p : Program) :
    derivedEqualities (elabProgram p) = derivedEqualities p := by
  have hs : (elabProgram p).structs = p.structs.map (elabStruct p) := rfl
  simp only [derivedEqualities, hs, List.filterMap_map, Function.comp_def, elabStruct,
    equatable_eq, equalityEvents_eq]
  rfl

end DeclPreservation

/-- Elaborating bodies preserves the destructor selected for every type. -/
theorem destructorOf_elabProgram (p : Program) (t : Ty) :
    destructorOf (elabProgram p) t = destructorOf p t := by
  induction t using Ty.ind with
  | struct n =>
    simp only [destructorOf, DeclPreservation.findStruct_eq]
    cases findStruct p n with
    | none => rfl
    | some sd => simp [elabStruct]
  | list _ ih | array _ _ ih => exact ih
  | listIter _ k ih => cases k <;> first | rfl | exact ih
  | num _ | bool | str | string | noneType | unknown | fn _ _ _ _ _ => rfl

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
  simp only [elaborateSource, checkInst, checkInstBodies, synthesizedDestructors_elabProgram,
    DeclPreservation.derivedEqualities_eq]

/-- When elaboration preserves all terms, checking the explicit result gives
the same verdict as checking source. Fragments can establish this by proving
that none of their values require inserted ownership operations. -/
theorem checkElaborated_of_fixed (p : SourceProgram) (h : (elaborateSource p).core = p.core) :
    checkElaborated (elaborateSource p) = checkProgram p.core := by
  change elabProgram p.core = p.core at h
  change checkWithBodies (unmoveProgram (elabProgram p.core))
      (Thunk.pure (unmoveProgram (elabProgram p.core))) =
    checkWithBodies p.core (Thunk.mk fun _ => elabProgram p.core)
  rw [h, unmoveProgram_source]
  rfl

end MojoGrimoire.Check
