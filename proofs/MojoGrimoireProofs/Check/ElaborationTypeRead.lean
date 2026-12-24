import MojoGrimoireProofs.Check.ElaborationTypeDrops

/-!
Successful reads in a scope with extra cells and different ownership histories. A local alias retains the origins of its access record. Implicit copies observe the same copy policy.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput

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

/-- Locating a place as a reference target changes nothing: it types the
place, finds its variable, and rejects an invalidated reference, but reads
no value and requires nothing initialized. -/
theorem locate_readonly (p : Program) (q : Place) : ReadOnly (locatePlace p q) := by
  unfold locatePlace
  apply (type_readonly p q).bind; intro t
  apply (readonly_lookup _).bind; intro v
  cases v.access with
  | alias os mutable sub tmp =>
    apply Preserves.get.bind; intro st
    split
    · apply (throw_readonly _ _).bind; intro
      exact Preserves.pure t
    · exact Preserves.pure t
  | _ => exact Preserves.pure t

theorem copy_policy (p : Program) (t : Ty) (s lowered mid : State) (policy : lowered.copyChecks = s.copyChecks)
    (ok : (requireImplicitCopy p t).run s = .ok ((),mid)) :
    (requireImplicitCopy p t).run lowered = .ok ((),lowered) := by
  simp only [requireImplicitCopy, bind_value (show (get : CheckM State).run s = .ok (s,s) from rfl)] at ok
  simp only [requireImplicitCopy, bind_value (show (get : CheckM State).run lowered = .ok (lowered,lowered) from rfl), policy]
  revert ok
  repeat' split
  all_goals intro ok; first | rfl | (cases ok; done)

end MojoGrimoire.Check.TypeCleanup
