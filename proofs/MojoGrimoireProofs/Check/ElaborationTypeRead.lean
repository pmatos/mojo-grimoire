import MojoGrimoireProofs.Check.ElaborationTypeDrops

/-!
Successful reads in a scope with extra cells and different ownership histories. A local alias retains the origins of its access record. Implicit copies observe the same copy policy.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput

theorem throw_readonly (k : Stage) (err : CheckError) : ReadOnly (flowThrowAt k err) := by
  unfold flowThrowAt flowCheckAt
  apply Preserves.get.bind
  intro s
  split <;> first | apply Preserves.pure | apply Preserves.throw

theorem init_readonly (v : VarState) (q : Place) : ReadOnly (requireInit v q) := by
  unfold requireInit
  dsimp only
  split
  · exact Preserves.pure _
  · exact throw_readonly _ _

def originsStep (q : Place) (_ : PUnit) : CheckM (ForInStep PUnit) := do
  requireInit (← lookup (splitPlace q).1) q
  pure (.yield .unit)

theorem origin_presence (origins : List Place) (s out : State) (v : PUnit)
    (accepted : (forIn origins PUnit.unit originsStep).run s = .ok (v,out)) :
    ∀ q ∈ origins, ∃ w, visible (splitPlace q).1 s = some w := by
  induction origins generalizing s with
  | nil => simp
  | cons q qs ih =>
    rw [List.forIn_cons] at accepted
    obtain ⟨step,mid,read,rest⟩ := bind_success accepted
    unfold originsStep at read
    obtain ⟨w,ins,found,checked⟩ := bind_success read
    obtain ⟨seen,same⟩ := lookup_source _ s ins w found
    subst ins
    obtain ⟨_,result,initial,finished⟩ := bind_success checked
    have same : result = s := init_readonly w q s result () initial
    subst result
    change Except.ok (ε := CheckError) (.yield PUnit.unit,s) = .ok (step,mid) at finished
    cases finished
    have tail := ih s rest
    intro p member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨w,seen⟩
    · exact tail _ later

theorem bind_value {α β} {act : CheckM α} {cont : α → CheckM β} {s mid : State} {value : α}
    (pass : act.run s = .ok (value,mid)) : (act >>= cont).run s = (cont value).run mid := by
  rw [StateT.run_bind,pass]; rfl

end MojoGrimoire.Check.TypeCleanup
