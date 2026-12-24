import MojoGrimoireProofs.Check.ElaborationCallReads

/-!
Reachable acceptance of a free call on ordinary whole variables proves
that each input is readable without a separate initialization premise.
The actual last-use pass then preserves the result type.
-/

namespace MojoGrimoire.Check.CallInput

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallBorrow CallLive

/-- Invert the actual free-call check across argument matching, deferred reads, reference invalidation and instantiation. -/
theorem call_input_state (p : Program) (s out : State) (f : Name) (sig : Signature) (xs : List Name)
    (asRef : Bool) (t : Ty) (callee : callSig p f = .ok sig) (phase : s.phase = .flow) (reachable : s.live = true)
    (scope : ∀ x ∈ xs, ordinary x s) (checked : (checkExprAs p asRef (.call f (places xs))).run s = .ok (t,out)) :
    storage out = storage s ∧ ∀ x ∈ xs, wholeBinding x out := by
  let args := places xs
  let fit := if (findStruct p f).isSome then Fit.init (.struct f) else .call
  let matching : CheckM Ty := do
    requireInPlace f args
    rejectCalledVar p f (typeArgs p args)
    let locs ← locationArgs p sig.params args
    let ks ← callOrder (ownArgs p args)
      (lateResolution p (← get).resolved f <|> arityMisfit fit f sig.params.length args.length) locs
      (checkArgs p fit f .call sig.params args sig.params.length args.length)
    finishCall p asRef false f sig args ks
  have found : matching.run s = .ok (t,out) := by
    dsimp only [matching,args,fit]
    cases xs with
    | nil =>
      simp only [places,List.map_nil] at checked
      rw [checkExprAs.eq_8] at checked
      · simp only [places,List.map_nil]
        obtain ⟨_,mid,resolved,next⟩ := bind_success checked
        have stable : mid = s := resolve_callee_state _ _ _ s mid () resolved
        subst mid
        simpa only [callee] using next
      · intro _ _ bad; cases bad
    | cons x xs =>
      simp only [places,List.map_cons] at checked
      rw [checkExprAs.eq_7] at checked
      obtain ⟨_,between,resolved,typing⟩ := bind_success checked
      have first : between = s := resolve_callee_state _ _ _ s between () resolved
      subst between
      obtain ⟨_,mid,probe,next⟩ := bind_success typing
      have stable : mid = s := type_first_state _ _ _ _ s mid () probe
      subst mid
      simp only [places,List.map_cons]
      simpa only [callee] using next
  unfold matching at found
  obtain ⟨_,mid,first,post⟩ := bind_success found
  have stable : mid = s := inplace_state f xs s mid () first
  subst mid
  obtain ⟨_,mid,scopeCheck,post⟩ := bind_success post
  have stable : mid = s := reject_called_state _ _ _ s mid () scopeCheck
  subst mid
  obtain ⟨locs,mid,located,post⟩ := bind_success post
  have stable : mid = s := location_state p sig.params xs s mid locs located
  subst mid
  obtain ⟨st,mid,atGet,post⟩ := bind_success post
  change Except.ok (ε := CheckError) (s,s) = .ok (st,mid) at atGet
  cases atGet
  obtain ⟨ks,mid,order,finished⟩ := bind_success post
  have accepted := order_ok _ _ _ _ s mid ks order
  obtain ⟨stable,shape,full⟩ := args_state p s mid sig.params xs fit f .call _ _ phase reachable scope ks accepted
  subst mid
  subst ks
  have frame := finish_storage p sig xs f s out asRef t full finished
  exact ⟨frame,fun x h => whole_storage x s out frame (full x h)⟩

/-- Every accepted reachable free call on ordinary named whole slots rechecks with its actual strict releases; original acceptance supplies all initialization facts. -/
theorem accepted_call (ctx : Ctx) (top : Bool) (f : Name) (sig : Signature) (args : List Name)
    (after : List Place) (s mid : State) (asRef : Bool) (t : Ty) (callee : callSig ctx.prog f = .ok sig)
    (normal : ∀ x ∈ args, ctx.sl.of (.var x) = [.var x]) (unique : ctx.owned.Nodup)
    (scope : ∀ x ∈ args, ordinary x s) (owners : ∀ x ∈ args, .var x ∈ ctx.owned → (visible x s).any (·.access == .owned) = true)
    (phase : s.phase = .flow) (reachable : s.live = true)
    (value : (checkExprAs ctx.prog asRef (.call f (places args))).run s = .ok (t,mid)) :
    let actual := elabExpr ctx top (.call f (places args)) after
    ∃ out, Consumed actual.dropped mid out ∧ (checkExprAs ctx.prog asRef actual.out).run s = .ok (t,out) := by
  obtain ⟨same,ready⟩ := call_input_state ctx.prog s mid f sig args asRef t callee phase reachable scope value
  have sameVars := congrArg Prod.fst same
  change mid.vars = s.vars at sameVars
  have finalPhase := congrArg (fun st => st.2.1) same
  change mid.phase = s.phase at finalPhase
  apply checked_call ctx top f sig args after s mid asRef t callee normal unique value (by rw [finalPhase,phase]; intro bad; cases bad)
  · intro x member owned _
    exact whole_owned x mid (ready x member) (by simpa [visible,sameVars] using owners x member owned)
  · intro prm x paired _ _
    exact ready x (List.of_mem_zip paired).2

end MojoGrimoire.Check.CallInput
