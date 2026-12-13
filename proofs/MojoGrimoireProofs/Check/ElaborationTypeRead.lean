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

theorem quiet_init (v : VarState) (q : Place) (s : State) (silent : Silent s) : (requireInit v q).run s = .ok ((),s) := by
  unfold requireInit
  dsimp only
  split <;> first | rfl | exact skip_flow _ silent _ _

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

theorem quiet_origins (origins : List Place) (s : State) (silent : Silent s)
    (existsHere : ∀ q ∈ origins, ∃ w, visible (splitPlace q).1 s = some w) :
    (forIn origins PUnit.unit originsStep).run s = .ok (.unit,s) := by
  induction origins with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨w,seen⟩ := existsHere q List.mem_cons_self
    have head : (originsStep q .unit).run s = .ok (.yield .unit,s) := by
      unfold originsStep
      rw [StateT.run_bind,lookup_visible _ s w seen]
      change (do requireInit w q; pure (.yield .unit) : CheckM (ForInStep PUnit)).run s = _
      rw [StateT.run_bind,quiet_init w q s silent]
      rfl
    rw [List.forIn_cons,StateT.run_bind,head]
    exact ih fun p h => existsHere p (List.mem_cons_of_mem _ h)

theorem bind_value {α β} {act : CheckM α} {cont : α → CheckM β} {s mid : State} {value : α}
    (pass : act.run s = .ok (value,mid)) : (act >>= cont).run s = (cont value).run mid := by
  rw [StateT.run_bind,pass]; rfl

theorem choose_read (p : Program) (s lowered mid : State) (q : Place) (ty : Ty)
    (scope : Extends s lowered) (silent : Silent lowered)
    (source : (readPlace p q).run s = .ok (ty,mid)) : (readPlace p q).run lowered = .ok (ty,lowered) := by
  unfold readPlace at source ⊢
  obtain ⟨t,slot,typed,rest⟩ := bind_success source
  have stable : slot = s := type_readonly p q s slot t typed
  subst slot
  obtain ⟨v,u,found,finished⟩ := bind_success rest
  obtain ⟨seen,same⟩ := lookup_source _ s u v found
  subst u
  obtain ⟨w,visible,_,access⟩ := scope _ v seen
  have lowerTy := preserves_place p s lowered s q t scope typed
  rw [bind_value lowerTy,bind_value (lookup_visible _ lowered w visible)]
  cases kind : v.access with
  | alias os mutable sub tmp =>
    rw [access,kind]
    simp only [kind] at finished
    let stale (z : State) (name : Name) : CheckM Unit :=
      if z.stale.contains name || z.interior.contains name then flowThrow (.invalidatedReference q) else pure ()
    have getOriginal : (get : CheckM State).run s = .ok (s,s) := rfl
    rw [bind_value getOriginal] at finished
    have sourceLoop : (do stale s v.name; let _ ← forIn (os.map (rebase · q)) PUnit.unit originsStep; pure t : CheckM Ty).run s = .ok (ty,mid) := by
      unfold originsStep
      by_cases bad : (s.stale.contains v.name || s.interior.contains v.name) = true
      all_goals simpa only [stale,bad,Bool.false_eq_true,ite_true,ite_false,pure_bind] using finished
    obtain ⟨_,u,reference,tail⟩ := bind_success sourceLoop
    have ro : ReadOnly (stale s v.name) := by unfold stale; split <;> first | exact throw_readonly _ _ | exact Preserves.pure _
    have same : u = s := ro s u () reference
    subst u
    obtain ⟨⟨⟩,last,checked,ret⟩ := bind_success tail
    change Except.ok (ε := CheckError) (t,last) = .ok (ty,mid) at ret
    injection ret with eq
    have result : ty = t := (congrArg Prod.fst eq).symm
    subst ty
    have retained := origin_presence (os.map (rebase · q)) s last _ checked
    have ready := quiet_origins (os.map (rebase · q)) lowered silent (fun place mem => by
      obtain ⟨v,seen⟩ := retained place mem
      obtain ⟨w,seen,_,_⟩ := scope _ v seen
      exact ⟨w,seen⟩)
    have getLowered : (get : CheckM State).run lowered = .ok (lowered,lowered) := rfl
    dsimp only
    rw [bind_value getLowered]
    by_cases bad : (lowered.stale.contains w.name || lowered.interior.contains w.name) = true
    · simp only [bad,ite_true]
      have clear : (flowThrow (.invalidatedReference q)).run lowered = .ok ((),lowered) := skip_flow lowered silent .uses _
      rw [bind_value clear]
      change (do let _ ← forIn (os.map (rebase · q)) PUnit.unit originsStep; pure t : CheckM Ty).run lowered = _
      rw [bind_value ready]; rfl
    · simp only [ite_eq_right bad]
      change (do let _ ← forIn (os.map (rebase · q)) PUnit.unit originsStep; pure t : CheckM Ty).run lowered = _
      rw [bind_value ready]; rfl
  | _ =>
    rw [access,kind]
    simp only [kind] at finished
    obtain ⟨_,_,_,done⟩ := bind_success finished
    cases done
    change (do requireInit w q; pure ty : CheckM Ty).run lowered = _
    rw [StateT.run_bind,quiet_init w q lowered silent]
    rfl

theorem read_readonly (p : Program) (q : Place) : ReadOnly (readPlace p q) := by
  unfold readPlace
  apply (type_readonly p q).bind; intro t
  apply (readonly_lookup _).bind; intro v
  cases v.access with
  | alias os mutable sub tmp =>
    apply Preserves.get.bind; intro st
    split
    all_goals try (apply (throw_readonly _ _).bind; intro)
    all_goals
      apply Preserves.bind _ (fun _ => Preserves.pure t)
      apply Preserves.loop; intro o _ _
      apply (readonly_lookup _).bind; intro w
      exact (init_readonly w o).bind (fun _ => Preserves.pure _)
  | _ => exact (init_readonly _ _).bind fun _ => Preserves.pure _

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
  simp [requireImplicitCopy,policy] at ok ⊢
  split at ok
  · contradiction
  · rename_i h
    rw [ite_eq_right h]; rfl

theorem use_place (p : Program) (s lowered mid : State) (q : Place) (t : Ty) (asRef : Bool)
    (scope : Extends s lowered) (silent : Silent lowered) (policy : lowered.copyChecks = s.copyChecks)
    (source : (usePlace p asRef q).run s = .ok (t,mid)) : (usePlace p asRef q).run lowered = .ok (t,lowered) := by
  cases asRef with
  | true => exact choose_read p s lowered mid q t scope silent source
  | false =>
    change (copyPlace p q).run s = _ at source
    change (copyPlace p q).run lowered = _
    unfold copyPlace at source ⊢
    obtain ⟨u,inner,read,tail⟩ := bind_success source
    have same : inner = s := read_readonly p q s inner u read
    subst inner
    obtain ⟨_,out,check,final⟩ := bind_success tail
    change Except.ok (ε := CheckError) (u,out) = .ok (t,mid) at final
    cases final
    rw [bind_value (choose_read p s lowered s q t scope silent read),bind_value (copy_policy p t s lowered mid policy check)]
    rfl

end MojoGrimoire.Check.TypeCleanup
