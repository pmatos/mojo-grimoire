import MojoGrimoireProofs.Check.ElaborationTypeScope

/-!
Strict and conditional destruction of a typed and writable root or field during ordinary type checking or in unreachable code. The resulting history can change without altering any binding’s declared type or access.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput

theorem head_end (p : Program) (s mid : State) (q : Place) (qs : List Place) (ret : Ty) (target : Option Place)
    (v : VarState) (seen : visible (splitPlace q).1 s = some v) (plain : (v.access matches .alias ..) = false)
    (ran : (checkDrop p q false target).run s = .ok ((),mid)) :
    (endDrops p (q::qs) ret target).run s = (endDrops p qs ret target).run mid := by
  have found : (lookup (splitPlace q).1).run s = pure (v,s) := lookup_visible _ s v seen
  have released : (checkDrop p q false target).run s = pure ((),mid) := ran
  cases h : v.access <;> first | contradiction | skip
  all_goals
    simp [endDrops,List.forIn_cons,StateT.run_bind,found,h,released] at plain ⊢

end MojoGrimoire.Check.TypeCleanup
