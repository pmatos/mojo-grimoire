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

end MojoGrimoire.Check.TypeCleanup
