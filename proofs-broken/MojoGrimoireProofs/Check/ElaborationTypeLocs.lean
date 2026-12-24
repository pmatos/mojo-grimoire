import MojoGrimoireProofs.Check.ElaborationTypeAlias

/-!
The locations that an operand reports in two states of the same shape
(`TypeCleanup.Same`). Whether a call is hidden by a variable, whether a
place may be changed through, and where a reference may point depend only
on the names, declared types and access modes of the bindings, so every
located operand gives the same origins, in either state, and leaves it
unchanged.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput

/-- A typed probe of a place that turns a failure into `none`. -/
theorem probe_agrees {s out : State} (frame : Same s out) (p : Program) (q : Place) {β : Type}
    (f : Ty → Option β) :
    Agrees (tryCatch (do pure (f (← placeTy p q))) fun _ => pure none) s out := by
  cases hs : (placeTy p q).run s with
  | ok pair =>
    obtain ⟨t,mid⟩ := pair
    have same : mid = s := type_readonly p q s mid t hs
    subst same
    have ho := preserves_place p mid out mid q t frame.fwd hs
    refine ⟨f t,?_,?_⟩
    · show tryCatch ((placeTy p q >>= fun t => pure (f t)).run mid) _ = _
      rw [bind_value hs]; rfl
    · show tryCatch ((placeTy p q >>= fun t => pure (f t)).run out) _ = _
      rw [bind_value ho]; rfl
  | error e =>
    cases ho : (placeTy p q).run out with
    | ok pair =>
      obtain ⟨t,mid⟩ := pair
      have same : mid = out := type_readonly p q out mid t ho
      subst same
      have back := preserves_place p mid s mid q t frame.bwd ho
      rw [hs] at back; cases back
    | error e' =>
      refine ⟨none,?_,?_⟩
      · show tryCatch ((placeTy p q >>= fun t => pure (f t)).run s) _ = _
        rw [StateT.run_bind,hs]; rfl
      · show tryCatch ((placeTy p q >>= fun t => pure (f t)).run out) _ = _
        rw [StateT.run_bind,ho]; rfl


/-- Whether a place is the element of an `Int` depends only on the declared
types of the bindings, so both states agree on it and neither changes. -/
theorem intElem_agrees {s out : State} (frame : Same s out) (p : Program) (q : Place) :
    Agrees (intElem p q) s out := by
  cases q with
  | index b i => exact probe_agrees frame p b (fun t => some (t == .int))
  | var x => exact Agrees.ret _ s out
  | field _ f => exact Agrees.ret _ s out
  | transferred b => exact Agrees.ret _ s out

/-- Whether a place is the element of an `Int`, as a boolean, agrees. -/
theorem intElemBool_agrees {s out : State} (frame : Same s out) (p : Program) (q : Place) :
    Agrees (intElemBool p q) s out :=
  (intElem_agrees frame p q).bind fun _ => Agrees.ret _ s out

mutual
theorem lateCall_agrees {s out : State} (frame : Same s out) (p : Program) :
    (e : Expr) → Agrees (lateCall p e) s out
  | .call f args => by
    unfold lateCall
    split
    · exact Agrees.ret _ s out
    · apply hidden_agrees frame f
      intro v w same
      rw [← same]
      by_cases hv : v.isSome = true
      · simp only [hv,ite_true]; exact Agrees.ret _ s out
      · simp only [hv,Bool.false_eq_true,ite_false]
        split
        · exact lateArgs_agrees frame p _ _ _
        · exact Agrees.ret _ s out
  | .method q m args => by
    unfold lateCall
    refine (probe_agrees frame p q (fun t => (methodSig p t m args.length).toOption)).bind fun sig => ?_
    split
    · exact lateArgs_agrees frame p _ _ _
    · exact Agrees.ret _ s out
  | .withDrops e _ _ _ => by unfold lateCall; exact lateCall_agrees frame p e
  | .int _ | .bool _ | .str _ | .place _ | .transfer _ | .copy _ | .unary .. | .binary ..
    | .list .. | .listInit .. | .temp .. => by unfold lateCall; exact Agrees.ret _ s out

theorem lateArgs_agrees {s out : State} (frame : Same s out) (p : Program) (os : List Name) :
    (params : List Param) → (args : List Expr) → Agrees (lateArgs p os params args) s out
  | prm :: prms, a :: args => by
    unfold lateArgs
    refine (lateCall_agrees frame p a).bind fun b => ?_
    split
    · exact Agrees.ret _ s out
    · exact lateArgs_agrees frame p os prms args
  | [], _ => by unfold lateArgs; exact Agrees.ret _ s out
  | _ :: _, [] => by unfold lateArgs; exact Agrees.ret _ s out
end

mutual
theorem locOfAs_agrees {s out : State} (frame : Same s out) (p : Program) (strict : Bool)
    {mutableOf : Place → CheckM Bool} (mo : ∀ q, Agrees (mutableOf q) s out) :
    (e : Expr) → Agrees (locOfAs p strict e mutableOf) s out
  | .place q => by
    unfold locOfAs
    exact resolved_agrees frame mo q (fun l m => some (l,m))
  | .call f args => by
    unfold locOfAs
    apply hidden_agrees frame f
    intro v w same
    rw [← same]
    by_cases hv : v.isSome = true
    · simp only [hv,ite_true]; exact Agrees.ret _ s out
    · simp only [hv,Bool.false_eq_true,ite_false]
      split
      · exact originsOf_agrees frame p strict mo _ _ _
      · exact Agrees.ret _ s out
  | .method q m args => by
    unfold locOfAs
    refine (probe_agrees frame p q (fun t => (methodSig p t m args.length).toOption)).bind fun sig => ?_
    split
    · rename_i self params _ os _
      refine (originsOf_agrees frame p strict mo os params args).bind fun r => ?_
      split
      · rename_i rest mr
        split
        · rename_i recv
          split
          · exact resolved_agrees frame mo q (fun l b => some (l ++ rest,passOn recv.conv b && mr))
          · exact Agrees.ret _ s out
        · exact Agrees.ret _ s out
      · exact Agrees.ret _ s out
    · exact Agrees.ret _ s out
  | .withDrops e _ _ _ => by unfold locOfAs; exact locOfAs_agrees frame p strict mo e
  | .int _ | .bool _ | .str _ | .transfer _ | .copy _ | .unary .. | .binary ..
    | .list .. | .listInit .. | .temp .. => by unfold locOfAs; exact Agrees.ret _ s out

theorem originsOf_agrees {s out : State} (frame : Same s out) (p : Program) (strict : Bool)
    {mutableOf : Place → CheckM Bool} (mo : ∀ q, Agrees (mutableOf q) s out) (os : List Name) :
    (params : List Param) → (args : List Expr) → Agrees (originsOf p strict os params args mutableOf) s out
  | prm :: prms, a :: args => by
    unfold originsOf
    refine (originsOf_agrees frame p strict mo os prms args).bind fun r => ?_
    split
    · rename_i rest m
      by_cases hv : (os.contains prm.name && prm.conv == .owned) = true
      · rw [ite_eq_left hv]
        have getO : (get : CheckM State).run out = .ok (out,out) := rfl
        refine ⟨_, rfl, ?_⟩
        cases a <;> first | rfl | (rw [bind_value getO]; dsimp only; rw [resolve_same frame]; rfl)
      rw [ite_eq_right hv]
      by_cases hc : os.contains prm.name = true
      · rw [ite_eq_left hc]
        split
        · refine (intElemBool_agrees frame p ?_).bind fun b => ?_
          cases b with
          | false =>
            refine (locOfAs_agrees frame p strict mo a).bind fun l => ?_
            split <;> exact Agrees.ret _ s out
          | true => exact Agrees.ret _ s out
        · refine (locOfAs_agrees frame p strict mo a).bind fun l => ?_
          split <;> exact Agrees.ret _ s out
      · rw [ite_eq_right hc]
        exact Agrees.ret _ s out
    · exact Agrees.ret _ s out
  | [], _ => by unfold originsOf; exact Agrees.ret _ s out
  | _ :: _, [] => by unfold originsOf; exact Agrees.ret _ s out
end


theorem locOf_agrees {s out : State} (frame : Same s out) (p : Program) (e : Expr) :
    Agrees (locOf p e) s out := by
  obtain ⟨r,hs,ho⟩ := locOfAs_agrees frame p s.strictOrigins (passedMutable_agrees frame) e
  have getO : (get : CheckM State).run out = .ok (out,out) := rfl
  refine ⟨r,hs,?_⟩
  · show (get >>= fun st => locOfAs p st.strictOrigins e passedMutable).run out = _
    have strict : out.strictOrigins = s.strictOrigins := by rw [frame.2]
    rw [bind_value getO,strict]; exact ho

/-- The locations that any operand reports are the same in two states of the
same shape, and reporting them changes neither. -/
theorem locsOf_agrees {s out : State} (frame : Same s out) (p : Program) (e : Expr) :
    Agrees (locsOf p e) s out :=
  (locOf_agrees frame p e).bind fun _ => Agrees.ret _ s out

end MojoGrimoire.Check.TypeCleanup
