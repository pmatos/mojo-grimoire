import MojoGrimoireProofs.Check.ElaborationCallChanges

/-!
Declared types and access modes in the visible source scope. Additional hidden cells and different ownership histories preserve the types of successful place projections.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput

theorem preserves_place (p : Program) (s lowered mid : State) (q : Place) (t : Ty) (scope : Extends s lowered)
    (source : (placeTy p q).run s = .ok (t,mid)) :
    (placeTy p q).run lowered = .ok (t,lowered) := by
  match q with
  | .var x =>
    rw [placeTy] at source ⊢
    obtain ⟨v,u,lookup,done⟩ := CallInput.bind_success source
    obtain ⟨seen,_⟩ := lookup_source x s u v lookup
    obtain ⟨w,visible,ty,_⟩ := scope x v seen
    rw [StateT.run_bind,lookup_visible x lowered w visible]
    cases done
    exact congrArg (fun t => Except.ok (t,lowered)) ty
  | .field a f =>
    rw [placeTy] at source ⊢
    obtain ⟨base,u,left,right⟩ := CallInput.bind_success source
    rw [StateT.run_bind,preserves_place p s lowered u a base scope left]
    exact lift_same _ u mid lowered t right
  | .index a i =>
    rw [placeTy] at source ⊢
    obtain ⟨base,u,left,right⟩ := CallInput.bind_success source
    rw [StateT.run_bind,preserves_place p s lowered u a base scope left]
    exact lift_same _ u mid lowered t right
  | .transferred a => exact preserves_place p s lowered mid a t scope source

theorem Legal.extends {p : Program} {s out : State} {q : Place} (legal : Legal p s q) (frame : Extends s out) : Legal p out q := by
  obtain ⟨v,t,visible,ty,direct,plain,write⟩ := legal
  obtain ⟨w,seen,_,access⟩ := frame _ v visible
  exact ⟨w,t,seen,preserves_place p s out s q t frame ty,direct,access ▸ plain,access ▸ write⟩

end MojoGrimoire.Check.TypeCleanup
