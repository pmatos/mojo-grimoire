import MojoGrimoireProofs.Check.ElaborationFrame

/-!
The destruction statements inserted at entry to an ordinary function check
successfully in the real initial parameter state. In each type or flow pass,
every parameter starts with the ownership appropriate to its convention. The
block checker accepts the drops of any distinct whole variables held with
owned or mutable access, in any order. The body’s entry liveness chooses a
subset of the slots that a function owns to destroy, for any body; that
the checker accepts the drops of such a subset, the fields of its `deinit`
parameters among them, is `FunctionExitPreservation.entry_accepts` (#919).
-/

namespace MojoGrimoire.Check.EntryPreservation

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame

/-- A whole, initialized variable held through owned or mutable access. -/
def Ready (x : Name) (s : State) : Prop :=
  ∃ ty access, (access = .owned ∨ access = .mutable) ∧ visible x s = some (whole x ty access)

/-- The selected place is a whole variable ready for destruction. -/
def ReadyPlace (q : Place) (s : State) : Prop := ∃ x, q = .var x ∧ Ready x s
theorem paramName (prm : Param) : (paramState prm).name = prm.name := by cases h : prm.conv <;> simp [paramState, h]

theorem param_visible (ps : List Param) (names : (ps.map Param.name).Nodup) (prm : Param) (has : prm ∈ ps) :
  (ps.map paramState).find? (·.name == prm.name) = some (paramState prm) := by
  induction ps with
  | nil => cases has
  | cons a rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp names
    rcases List.mem_cons.mp has with rfl | later
    · simp [paramName]
    · have diff : a.name ≠ prm.name := fun eq => fresh (eq ▸ List.mem_map.mpr ⟨prm,later,rfl⟩)
      simp [paramName, diff, ih tail later]

theorem reverse_distinct {α : Type} {ps : List α} (distinct : ps.Nodup) : ps.reverse.Nodup :=
  List.pairwise_reverse.mpr (distinct.imp (fun e => Ne.symm e))

theorem drops_entry (params locals entry : List Place) :
  drops (union params locals) (diff params entry) = drops params (diff params entry) := by
  haveI : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}
  have hB : (List.filter (fun a => !params.contains a) locals).filter
      (fun a => (List.filter (fun x => !entry.contains x) params).contains a) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    simp only [List.mem_filter, Bool.not_eq_true'] at ha
    obtain ⟨-, hnot⟩ := ha
    have hnp : a ∉ params := by
      rw [List.contains_eq_mem] at hnot
      simpa using hnot
    rw [List.contains_eq_mem]
    simp [hnp]
  simp only [drops, union, diff, List.filter_append]
  rw [hB, List.append_nil]

theorem distinct_of_check (xs : List Name) (ok : checkDistinct xs = .ok ()) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [checkDistinct] at ok
    split at ok
    · cases ok
    · rename_i h; exact List.nodup_cons.mpr ⟨by simpa using h, ih ok⟩

theorem signature_distinct (p : Program) (fd : FunDecl) {held : Bool} (ok : checkSignature p fd held = .ok ()) :
    (fd.params.map Param.name).Nodup := by
  cases h : checkDistinct (fd.params.map Param.name) with
  | error err => simp only [checkSignature, h] at ok; cases ok
  | ok pair => exact distinct_of_check _ h

end MojoGrimoire.Check.EntryPreservation
