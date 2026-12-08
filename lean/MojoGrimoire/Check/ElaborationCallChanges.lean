import MojoGrimoire.Check.ElaborationCallOrder

/-!
State effects of a call that receives named variables. Access via mut or
ref may invalidate previously bound aliases, and a call returning a
reference may need an implicit copy. Both retain the storage projection.
-/

namespace MojoGrimoire.Check.CallInput

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallBorrow CallLive

theorem invalidated_readonly (p : Program) (m : Shape) : ReadOnly (invalidatedBy p m) := by
  unfold invalidatedBy
  apply Preserves.get.bind
  intro st
  apply Preserves.bind _ (fun _ => Preserves.pure _)
  apply Preserves.loop
  intro v mem acc
  cases h : v.access <;> first | exact Preserves.pure _ | skip
  apply Preserves.bind _ (fun _ => Preserves.pure _)
  apply Preserves.loop
  intro o member past
  split
  · apply (shape_readonly p _).bind; intro shape
    split <;> exact Preserves.pure _
  · exact Preserves.pure _

/-- Invalidating references after a mutable use can update unrelated alias and change records. The storage projection remains unchanged. -/
theorem change_storage (p : Program) (q : Place) : SameStorage (changePlace p q) := by
  unfold changePlace recordChange
  apply Preserves.get.bind; intro st
  apply Preserves.bind _ (fun _ => Preserves.pure _)
  apply Preserves.loop
  intro part mem acc
  apply (shape_readonly p _).observed.bind; intro shape
  apply (invalidated_readonly p _).observed.bind; intro names
  intro s out v ok
  cases ok; rfl

theorem changes_readonly (p : Program) (ps : List Param) (xs : List Name) : ReadOnly (changedArgs p ps (places xs)) := by
  induction ps generalizing xs with
  | nil => exact Preserves.pure _
  | cons prm ps ih =>
    cases xs with
    | nil => exact Preserves.pure _
    | cons x xs =>
      obtain ⟨conv, name, ty⟩ := prm
      cases conv
      · show ReadOnly (changedArgs p (⟨.read, name, ty⟩ :: ps) (.place (.var x) :: places xs))
        rw [changedArgs_cons_other p ⟨.read, name, ty⟩ ps (.place (.var x)) (places xs) (by simp) (by simp)]
        exact (ih xs).bind fun _ => Preserves.pure _
      · show ReadOnly (changedArgs p (⟨.mutable, name, ty⟩ :: ps) (.place (.var x) :: places xs))
        rw [changedArgs_cons_mutable_place p name ty ps (.var x) (places xs)]
        exact (ih xs).bind fun _ => Preserves.pure _
      · show ReadOnly (changedArgs p (⟨.owned, name, ty⟩ :: ps) (.place (.var x) :: places xs))
        rw [changedArgs_cons_other p ⟨.owned, name, ty⟩ ps (.place (.var x)) (places xs) (by simp) (by simp)]
        exact (ih xs).bind fun _ => Preserves.pure _
      · show ReadOnly (changedArgs p (⟨.ref, name, ty⟩ :: ps) (.place (.var x) :: places xs))
        rw [changedArgs_cons_ref_place p name ty ps (.var x) (places xs)]
        apply (ih xs).bind; intro rest
        exact (subscripts_readonly (.var x)).bind fun l => by split <;> exact Preserves.pure _
      · show ReadOnly (changedArgs p (⟨.out, name, ty⟩ :: ps) (.place (.var x) :: places xs))
        rw [changedArgs_cons_other p ⟨.out, name, ty⟩ ps (.place (.var x)) (places xs) (by simp) (by simp)]
        exact (ih xs).bind fun _ => Preserves.pure _
      · show ReadOnly (changedArgs p (⟨.deinit, name, ty⟩ :: ps) (.place (.var x) :: places xs))
        rw [changedArgs_cons_other p ⟨.deinit, name, ty⟩ ps (.place (.var x)) (places xs) (by simp) (by simp)]
        exact (ih xs).bind fun _ => Preserves.pure _

theorem ref_result_readonly (p : Program) (asRef : Bool) (sig : Signature) (xs : List Name) :
    ReadOnly (refResult p asRef sig (places xs)) := by
  unfold refResult
  cases h : sig.origin with
  | none => exact Preserves.pure _
  | some origins =>
    apply Preserves.bind
    rotate_left
    · intro
      cases asRef with
      | false => exact (readonly_implicit p sig.result).bind fun _ => Preserves.pure _
      | true => exact Preserves.pure _
    apply Preserves.loop
    intro pair member acc
    have mapped : sig.params.zip (places xs) = (sig.params.zip xs).map (fun d => (d.1,Expr.place (.var d.2))) := by
      simp [places,List.zip_map_right,Prod.map]
    rw [mapped] at member
    obtain ⟨⟨prm,x⟩,_,rfl⟩ := List.mem_map.mp member
    intro s out v ok
    have noIndex : intIndexed p (.var x) = pure false := rfl
    simp only [noIndex,pure_bind,Bool.and_false,Bool.false_eq_true,ite_false] at ok
    cases ok; rfl

theorem inst_storage (p : Program) (f : Name) : SameStorage (instCall p f) := by
  intro s out v run
  have stable (e : InstEvent) : SameStorage (instRecord e) := by
    intro start last u h
    simp [instRecord] at h
    split at h
    · split at h <;> cases h <;> rfl
    · split at h <;> cases h <;> rfl
  simp [instCall] at run
  split at run
  · split at run
    · exact stable _ _ _ _ run
    · cases run; rfl
  · cases run; rfl

theorem changed_storage (p : Program) (ps : List Param) (xs : List Name) :
    SameStorage (do for q in ← changedArgs p ps (places xs) do changePlace p q : CheckM Unit) := by
  apply (changes_readonly p ps xs).observed.bind; intro qs
  apply Preserves.bind _ (fun _ => Preserves.pure _)
  apply Preserves.loop
  intro q _ acc
  exact (change_storage p q).bind (fun _ => Preserves.pure _)

end MojoGrimoire.Check.CallInput
