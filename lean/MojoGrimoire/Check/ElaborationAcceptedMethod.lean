import MojoGrimoire.Check.ElaborationAcceptedCall

/-!
Reachable acceptance of a method on ordinary whole variables proves
the receiver and every argument readable. The actual last-use pass
preserves the result type even for mutable and reference parameters.
-/

namespace MojoGrimoire.Check.CallInput

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallBorrow CallLive

/-- The locations of a method's arguments, a generic index among them, are
found without changing the state. -/
theorem methodArgLocs_state (p : Program) (t : Ty) (m : Name) (params : List Param) (xs : List Name) :
    ReadOnly (methodArgLocs p t m params (places xs)) := by
  unfold methodArgLocs
  exact (location_state p (indexParams t m params) xs).bind fun _ =>
    (generic_state p t m xs).bind fun _ => Preserves.pure _

theorem after_storage (p : Program) (t : Ty) (q : Place) (m : Name) :
    SameStorage (afterMethod p t q m) := by
  unfold afterMethod
  split
  · exact Preserves.throw _
  · split
    · exact inst_storage p _
    · exact Preserves.pure _

theorem method_inputs (p : Program) (s out : State) (x f : Name) (ty : Ty) (sig : Signature)
    (self : Param) (xs : List Name) (asRef : Bool) (res : Ty) (load : ArgLoad) (typing : CheckM Unit)
    (selfParam : sig.self = some self) (phase : s.phase = .flow) (reachable : s.live = true)
    (scope : ∀ y ∈ x :: xs, ordinary y s)
    (checked : (methodCall p asRef (.var x) ty f (places xs) sig typing
      (fun fit => checkArgs p fit f load sig.params (places xs) sig.params.length (places xs).length)).run s = .ok (res,out)) :
    storage out = storage s ∧ ∀ y ∈ x :: xs, wholeBinding y out := by
  let fit := if overloaded ty f then Fit.overload (getterName f) else .call
  let resultOfArgs : CheckM (Nat × List (List Place × Nat)) := do
    deferMatch
      (misfitRest typing (checkArgs p fit f load sig.params (places xs) sig.params.length (places xs).length))
      (passPlace p fit f self.conv ty (.var x))
    let k ← mark
    pure (k,← checkArgs p fit f load sig.params (places xs) sig.params.length (places xs).length)
  let changes : CheckM Unit := do for q in ← changedArgs p sig.allParams (places (x :: xs)) do changePlace p q
  let finish (pair : Nat × List (List Place × Nat)) : CheckM Ty := do
    recheckLocs p (([.var x],pair.1) :: pair.2)
    copiedReceiver sig self (places xs)
    changes
    refResult p asRef sig (places xs)
  have prepared : ∃ receiver : List PassedLoc,
      (do let locs ← methodArgLocs p ty f sig.params (places xs)
          let pair ← callOrder typing (arityMisfit fit f sig.params.length (places xs).length) (receiver ++ locs) resultOfArgs
          finish pair).run s = .ok (res,out) := by
    unfold methodCall at checked
    have atGet : ∀ k : State → CheckM Ty, ((get : CheckM State) >>= k).run s = (k s).run s := fun _ => rfl
    rw [atGet] at checked
    dsimp only at checked
    cases mismatch : structMisfit p s.resolved ty f with
    | some err => rw [mismatch] at checked; contradiction
    | none =>
      simp only [mismatch,pure_bind] at checked
      obtain ⟨misfit,s1,sm,rest⟩ := bind_success checked
      cases misfit with
      | some err =>
        obtain ⟨u,s2,after,_⟩ := bind_success rest
        simp only [rejectMisfit] at after
        exact (no_reject_after typing err s1 s2 u after).elim
      | none =>
        have same1 : s1 = s := seqCallMisfit_places_readonly p ty f xs s s1 none sm
        rw [same1] at rest
        simp only [rejectMisfit,pure_bind,selfParam,consumedReceiver,Option.isNone_none,ite_true,plain_literals,
          no_cleanup,consumedArgs_places,List.forIn_nil,Bool.and_false,Bool.false_eq_true,ite_false,
          forM_checkArgLiteralDrops_places p xs] at rest
        by_cases takes : passedByValue p self = true
        · refine ⟨[],?_⟩
          simpa only [finish,changes,resultOfArgs,fit,places,List.map_cons,takes,ite_true,List.nil_append,
            consumedArgs_places,List.forIn_nil,bind_assoc,pure_bind,
            forM_checkArgLiteralDrops_places p xs] using rest
        · simp only [ite_eq_right takes] at rest
          obtain ⟨r,mid,read,valid⟩ := bind_success rest
          have same : mid = s := passed_state p self.conv (.var x) s mid r read
          subst mid
          refine ⟨[r],?_⟩
          simpa only [finish,changes,resultOfArgs,fit,places,List.map_cons,
            consumedArgs_places,List.forIn_nil,bind_assoc,pure_bind,
            forM_checkArgLiteralDrops_places p xs] using valid
  obtain ⟨receiver,prepared⟩ := prepared
  obtain ⟨locs,mid,located,post⟩ := bind_success prepared
  have stable : mid = s := methodArgLocs_state p ty f sig.params xs s mid locs located
  subst mid
  obtain ⟨pair,mid,order,ended⟩ := bind_success post
  have run := order_ok _ _ _ _ s mid pair order
  unfold resultOfArgs at run
  obtain ⟨_,u,selfRun,other⟩ := bind_success run
  replace selfRun := (deferMatch_agrees _ _ s _).mp selfRun
  obtain ⟨binding,seen,ordinarySelf⟩ := scope x List.mem_cons_self
  let receiverParam : Param := { self with ty := ty }
  obtain ⟨unchanged,selfFull⟩ := pass_state p s u x receiverParam fit f binding seen ordinarySelf phase reachable selfRun
  subst u
  obtain ⟨index,u,reading,more⟩ := bind_success other
  change Except.ok (ε := CheckError) (s.changes.length,s) = .ok (index,u) at reading
  cases reading
  obtain ⟨ks,u,inputs,paired⟩ := bind_success more
  change Except.ok (ε := CheckError) ((s.changes.length,ks),u) = .ok (pair,mid) at paired
  injection paired with pairEq
  have last := congrArg Prod.snd pairEq
  change u = mid at last
  subst u
  obtain ⟨same,shape,full⟩ := args_state p s mid sig.params xs fit f load _ _ phase reachable
    (fun y h => scope y (List.mem_cons_of_mem _ h)) ks inputs
  subst mid
  have allFull : ∀ y ∈ x :: xs, wholeBinding y s :=
    fun y h => (List.mem_cons.mp h).elim (fun eq => eq ▸ selfFull) (full y)
  have pairShape := (congrArg Prod.fst pairEq).symm
  change pair = (s.changes.length,ks) at pairShape
  rw [pairShape,shape] at ended
  change (do
    recheckLocs p (marks (x :: xs) s.changes.length)
    copiedReceiver sig self (places xs)
    changes
    refResult p asRef sig (places xs)).run s = .ok (res,out) at ended
  rw [StateT.run_bind,named_rechecks p (x::xs) s allFull] at ended
  have final := ((copiedReceiver_readonly sig self (places xs)).observed.bind fun _ =>
    (changed_storage p sig.allParams (x :: xs)).bind (fun _ => (ref_result_readonly p asRef sig xs).observed)) s out res ended
  exact ⟨final,fun y h => whole_storage y s out final (allFull y h)⟩

/-- Invert the actual method check, including the receiver, every explicit operand, the result origin and the method instantiation. -/
theorem method_input_state (p : Program) (s out : State) (x method : Name) (ty : Ty) (sig : Signature)
    (self : Param) (xs : List Name) (asRef : Bool) (res : Ty) (selfParam : sig.self = some self)
    (receiver : (visible x s).map VarState.ty = some ty) (callee : methodSig p ty method xs.length = .ok sig)
    (phase : s.phase = .flow) (reachable : s.live = true) (scope : ∀ y ∈ x :: xs, ordinary y s)
    (checked : (checkExprAs p asRef (.method (.var x) method (places xs))).run s = .ok (res,out)) :
    storage out = storage s ∧ ∀ y ∈ x :: xs, wholeBinding y out := by
  obtain ⟨v,seen,equal⟩ := Option.map_eq_some_iff.mp receiver
  have typed : (placeTy p (.var x)).run s = .ok (ty,s) := by
    rw [placeTy,StateT.run_bind,lookup_visible x s v seen]
    exact congrArg (fun t => Except.ok (t,s)) equal
  have arity : (places xs).length = xs.length := by simp [places]
  have resolved : calledMethodSig p ty method (places xs).length (typeArgs p (places xs)) = pure sig := by
    simp [calledMethodSig,arity,callee]
  have indices : checkIndices p (.var x) = pure () := checkIndices_var p x
  rw [checkExprAs.eq_9,indices,pure_bind] at checked
  obtain ⟨receiverType,before,found,checked⟩ := bind_success checked
  rw [typed] at found
  cases found
  rw [resolved,pure_bind] at checked
  obtain ⟨r,mid,called,post⟩ := bind_success checked
  obtain ⟨same,ready⟩ := method_inputs p s mid x method ty sig self xs asRef r _ _ selfParam phase reachable scope called
  have after : storage out = storage mid := by
    exact ((after_storage p ty (.var x) method).bind fun _ => (Preserves.pure r).observed) mid out res post
  exact ⟨after.trans same,fun y h => whole_storage y mid out after (ready y h)⟩

/-- Every accepted reachable method call on ordinary named whole slots rechecks with its actual releases under the resolved receiver type. -/
theorem accepted_method (ctx : Ctx) (top : Bool) (receiver method : Name) (ty : Ty) (sig : Signature) (self : Param)
    (args : List Name) (after : List Place) (s mid : State) (asRef : Bool) (result : Ty)
    (selfParam : sig.self = some self) (receiverTy : ctx.env.lookup receiver = some ty)
    (binding : (visible receiver s).map VarState.ty = some ty) (callee : methodSig ctx.prog ty method args.length = .ok sig)
    (normal : ∀ x ∈ receiver :: args, ctx.sl.of (.var x) = [.var x]) (unique : ctx.owned.Nodup)
    (scope : ∀ x ∈ receiver :: args, ordinary x s)
    (owners : ∀ x ∈ receiver :: args, .var x ∈ ctx.owned → (visible x s).any (·.access == .owned) = true)
    (phase : s.phase = .flow) (reachable : s.live = true)
    (value : (checkExprAs ctx.prog asRef (.method (.var receiver) method (places args))).run s = .ok (result,mid)) :
    let actual := elabExpr ctx top (.method (.var receiver) method (places args)) after
    ∃ out, Consumed actual.dropped mid out ∧ (checkExprAs ctx.prog asRef actual.out).run s = .ok (result,out) := by
  obtain ⟨frame,ready⟩ := method_input_state ctx.prog s mid receiver method ty sig self args asRef result selfParam binding callee phase reachable scope value
  have sameVars := congrArg Prod.fst frame
  change mid.vars = s.vars at sameVars
  have finalPhase := congrArg (fun st => st.2.1) frame
  change mid.phase = s.phase at finalPhase
  apply checked_method ctx top receiver method ty sig self args after s mid asRef result selfParam receiverTy (by simpa [visible,sameVars] using binding) callee normal unique value
    (by rw [finalPhase,phase]; intro bad; cases bad)
  · intro x member owned _
    exact whole_owned x mid (ready x member) (by simpa [visible,sameVars] using owners x member owned)
  · intro prm x paired _ _
    exact ready x (List.of_mem_zip paired).2

end MojoGrimoire.Check.CallInput
