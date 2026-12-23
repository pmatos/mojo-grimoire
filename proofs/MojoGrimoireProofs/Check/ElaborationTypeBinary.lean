import MojoGrimoireProofs.Check.ElaborationTypePreCall

/-!
Binary and short-circuit operations in the type pass.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput

theorem empty_end (p : Program) (t : Ty) (target : Option Place) : endDrops p [] t target = pure t := rfl

theorem zip_aligned (f : VarState → VarState → VarState) (a b : List VarState) (h : Aligned a b)
    (keeps : ∀ v w, bindingKey v = bindingKey w → bindingKey (f v w) = bindingKey v) :
    Aligned a (List.zipWith f a b) := by
  induction a generalizing b with
  | nil => rfl
  | cons v vs ih =>
    cases b with
    | nil => cases h
    | cons w ws =>
      simp only [Aligned,List.map_cons,List.cons.injEq] at h
      simp only [Aligned,List.zipWith_cons_cons,List.map_cons,List.cons.injEq]
      exact ⟨(keeps v w h.1).symm,ih ws h.2⟩

theorem join_aligned (a b : State) (h : Aligned a.vars b.vars) : Aligned a.vars (joinStates a b).vars := by
  unfold joinStates
  by_cases la : a.live = true
  · by_cases lb : b.live = true
    · simp only [la,lb,Bool.not_true,Bool.false_eq_true,ite_false]
      exact zip_aligned _ a.vars b.vars h (fun v w _ => rfl)
    · simp only [la,lb,Bool.not_true,Bool.false_eq_true,ite_false]
      simp only [Bool.not_eq_true] at lb
      simp only [Bool.not_false,ite_true]; exact Aligned.refl _
  · simp at la; simp [la]; exact h

end MojoGrimoire.Check.TypeCleanup
