import MojoGrimoire.Check.ElaborationTypePreCall
import MojoGrimoire.Check.Stmt

/-!
A reference bound with `ref`, or returned, to a call with releases around it
(#38). Elaboration wraps a call in `withDrops` when a value dies at it, so the
target of a `ref` binding or of a returned reference may be such a call. In a
quiet state outside instantiation, the wrapped target gives the type, origins
and mutability of the accepted unwrapped one, and its releases keep the shape
of the state (`TypeCleanup.Same`). Whether the target may point into a
temporary, and whether it is subscripted as one that may change, agree in two
states of the same shape, so a `ref` binding to the wrapped call keeps the
shape of the state that the binding to the call leaves.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput

theorem refCall_withDropsOf (p : Program) (c : Expr) (pre early post : List Place) :
    refCall p (withDropsOf c pre early post) = refCall p c := by
  unfold withDropsOf; split
  · rfl
  · rw [refCall]

theorem locOf_withDropsOf (p : Program) (c : Expr) (pre early post : List Place) :
    locOf p (withDropsOf c pre early post) = locOf p c := by
  unfold withDropsOf; split
  · rfl
  · simp only [locOf, locOfAs]

/-- The target of a reference that is no place is a call that `refCall`
checks as a reference, checked and located (`refLocated`). -/
theorem refTarget_call (p : Program) (fn : Name) (expected : Option Ty) (e : Expr)
    (notPlace : ∀ q, e ≠ .place q) :
    refTarget p fn e expected =
      (do if ← refCall p e then refLocated p e else throw CheckError.notAReference) := by
  cases e with
  | place q => exact absurd rfl (notPlace q)
  | _ => rfl

theorem withDropsOf_notPlace (c : Expr) (pre early post : List Place) (notPlace : ∀ q, c ≠ .place q) :
    ∀ q, withDropsOf c pre early post ≠ .place q := by
  intro q
  unfold withDropsOf; split
  · exact notPlace q
  · intro h; cases h

/-- A call located by reference with any releases around it gives the
located result of the unwrapped call, and keeps the shape of the state. -/
theorem refLocated_wrapped (p : Program) (s mid : State) (c : Expr) (pre early post : List Place)
    (r : Ty × List Place × Bool) (plain : ∀ op a b, c ≠ .binary op a b)
    (located : (refLocated p c).run s = .ok (r,mid)) (quiet : Silent mid) (phase : mid.phase ≠ .inst)
    (entered : ∃ start, Same mid start ∧ (checkPreCall p c pre none).run mid = .ok ((),start))
    (eligible : ∀ q ∈ early ++ post, Legal p mid q) :
    ∃ out, Same mid out ∧ (refLocated p (withDropsOf c pre early post)).run s = .ok (r,out) := by
  unfold refLocated at located ⊢
  obtain ⟨t,typed,checked,rest⟩ := bind_success located
  obtain ⟨found,st,ls,finish⟩ := bind_success rest
  obtain ⟨l,ks,_⟩ := locOf_agrees (Same.refl typed) p c
  have hl : found = l ∧ st = typed := by
    rw [ks] at ls; simp only [Except.ok.injEq,Prod.mk.injEq] at ls; exact ⟨ls.1.symm,ls.2.symm⟩
  obtain ⟨hf,hs⟩ := hl
  rw [hs] at finish
  clear hs ls
  subst hf
  rcases found with _ | ⟨o,m⟩
  · cases finish
  · cases finish
    obtain ⟨out,same,wrapped⟩ :=
      wrapped_call p s mid c true none pre early post t plain checked quiet phase entered eligible
    obtain ⟨l',os,oo⟩ := locOf_agrees same p c
    rw [ks] at os
    cases os
    refine ⟨out,same,?_⟩
    rw [bind_value wrapped]
    rw [locOf_withDropsOf, bind_value oo]
    rfl

/-- The target of a reference with releases around it, given the accepted
target that the unwrapped call is: the same type, origins and mutability, in
a state of the same shape. -/
theorem refTarget_wrapped (p : Program) (fn : Name) (expected : Option Ty) (s mid : State) (c : Expr)
    (pre early post : List Place) (r : Ty × List Place × Bool)
    (notPlace : ∀ q, c ≠ .place q) (plain : ∀ op a b, c ≠ .binary op a b)
    (target : (refTarget p fn c expected).run s = .ok (r,mid)) (quiet : Silent mid) (phase : mid.phase ≠ .inst)
    (entered : ∃ start, Same mid start ∧ (checkPreCall p c pre none).run mid = .ok ((),start))
    (eligible : ∀ q ∈ early ++ post, Legal p mid q) :
    ∃ out, Same mid out ∧ (refTarget p fn (withDropsOf c pre early post) expected).run s = .ok (r,out) := by
  rw [refTarget_call p fn expected c notPlace] at target
  rw [refTarget_call p fn expected _ (withDropsOf_notPlace c pre early post notPlace), refCall_withDropsOf]
  obtain ⟨b,gated,gate,rest⟩ := bind_success target
  cases b with
  | false => cases rest
  | true =>
    obtain ⟨out,same,wrapped⟩ := refLocated_wrapped p gated mid c pre early post r plain rest quiet phase entered eligible
    exact ⟨out,same,by rw [bind_value gate]; exact wrapped⟩

/-- Whether a place is reached through a reference that may point into a
temporary agrees in two states of the same shape. -/
theorem throughTemp_agrees {s out : State} (frame : Same s out) (q : Place) :
    Agrees (throughTemp q) s out := by
  refine ⟨_,rfl,?_⟩
  change Except.ok ((out.vars.find? _).any _,out) = Except.ok ((s.vars.find? _).any _,out)
  have h := frame.access (splitPlace q).1
  unfold visible at h
  cases hs : s.vars.find? (·.name == (splitPlace q).1) <;>
    cases ho : out.vars.find? (·.name == (splitPlace q).1) <;> simp_all

mutual
/-- Whether an operand may point into a temporary agrees in two states of
the same shape. -/
theorem tempOrigin_agrees {s out : State} (frame : Same s out) (p : Program) (direct : Bool) :
    (e : Expr) → Agrees (tempOrigin p direct e) s out
  | .place q => by unfold tempOrigin; exact throughTemp_agrees frame q
  | .call f args => by
    unfold tempOrigin
    apply hidden_agrees frame f
    intro v w same
    rw [← same]
    by_cases hv : v.isSome = true
    · simp only [hv,ite_true]; exact Agrees.ret _ s out
    · simp only [hv,Bool.false_eq_true,ite_false]
      split
      · exact tempArgs_agrees frame p direct _ _ _
      · exact Agrees.ret _ s out
  | .method q m args => by
    unfold tempOrigin
    refine (probe_agrees frame p q (fun t => (methodSig p t m args.length).toOption)).bind fun sig => ?_
    split
    · refine (throughTemp_agrees frame q).bind fun b => ?_
      split
      · exact Agrees.ret _ s out
      · exact tempArgs_agrees frame p direct _ _ _
    · exact Agrees.ret _ s out
  | .withDrops e _ _ _ => by unfold tempOrigin; exact tempOrigin_agrees frame p direct e
  | .int _ | .bool _ | .str _ | .transfer _ | .copy _ | .unary .. | .binary ..
    | .list .. | .listInit .. | .temp .. => by unfold tempOrigin; exact Agrees.ret _ s out

theorem tempArgs_agrees {s out : State} (frame : Same s out) (p : Program) (direct : Bool) (os : List Name) :
    (params : List Param) → (args : List Expr) → Agrees (tempArgs p direct os params args) s out
  | prm :: prms, a :: args => by
    unfold tempArgs
    refine (tempOrigin_agrees frame p direct a).bind fun b => ?_
    split
    · exact Agrees.ret _ s out
    · exact tempArgs_agrees frame p direct os prms args
  | [], _ => by unfold tempArgs; exact Agrees.ret _ s out
  | _ :: _, [] => by unfold tempArgs; exact Agrees.ret _ s out
end

theorem tempOrigin_withDropsOf (p : Program) (direct : Bool) (c : Expr) (pre early post : List Place) :
    tempOrigin p direct (withDropsOf c pre early post) = tempOrigin p direct c := by
  unfold withDropsOf; split
  · rfl
  · rw [tempOrigin]

/-- Every binding with its access as a subscript sees it. -/
def subscriptView (s : State) : State :=
  { s with vars := s.vars.map fun (v : VarState) => { v with access := v.access.asSubscripted } }

theorem Same.subscripted {s out : State} (frame : Same s out) : Same (subscriptView s) (subscriptView out) := by
  obtain ⟨aligned,rest⟩ := frame
  refine ⟨?_,?_⟩
  · have h := congrArg (List.map fun (k : Name × Ty × Access) => (k.1,k.2.1,k.2.2.asSubscripted)) aligned
    simpa [subscriptView,Aligned,bindingKey,List.map_map,Function.comp_def] using h
  · cases s; cases out
    simp only [State.mk.injEq] at rest
    obtain ⟨-,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := rest
    rfl

theorem subscriptView_run (s : State) :
    (set { s with vars := s.vars.map fun (v : VarState) => { v with access := v.access.asSubscripted } } :
      CheckM PUnit).run s = .ok ((),subscriptView s) := rfl

/-- Whether a reference is subscripted as one that may change agrees in two
states of the same shape. -/
theorem refSubscripts_agrees {s out : State} (frame : Same s out) (p : Program) (e : Expr) :
    Agrees (refSubscripts p e) s out := by
  have inner := frame.subscripted
  have getS : (get : CheckM State).run s = .ok (s,s) := rfl
  have getO : (get : CheckM State).run out = .ok (out,out) := rfl
  cases e with
  | place q =>
    obtain ⟨r,hs,ho⟩ := placeMutable_agrees inner q
    refine ⟨r,?_,?_⟩
    · unfold refSubscripts; rw [bind_value getS,bind_value (subscriptView_run s),bind_value hs]; rfl
    · unfold refSubscripts; rw [bind_value getO,bind_value (subscriptView_run out),bind_value ho]; rfl
  | _ =>
    obtain ⟨r,hs,ho⟩ := locOf_agrees inner p _
    refine ⟨(r.map (·.2)).getD false,?_,?_⟩
    · unfold refSubscripts; rw [bind_value getS,bind_value (subscriptView_run s),bind_value hs]; rfl
    · unfold refSubscripts; rw [bind_value getO,bind_value (subscriptView_run out),bind_value ho]; rfl

theorem refSubscripts_withDropsOf (p : Program) (c : Expr) (pre early post : List Place)
    (notPlace : ∀ q, c ≠ .place q) :
    refSubscripts p (withDropsOf c pre early post) = refSubscripts p c := by
  unfold withDropsOf; split
  · rfl
  · cases c with
    | place q => exact absurd rfl (notPlace q)
    | _ => simp only [refSubscripts,locOf,locOfAs]

/-- A failure checked after typing a value fails, whether it is reported
after the value is typed or at once. -/
theorem typedFirst_throw {α : Type} (typing : CheckM Unit) (err : CheckError) (s out : State) (r : α) :
    (typedFirst typing (throw err : CheckM α)).run s ≠ .ok (r,out) := by
  intro h
  unfold typedFirst at h
  change (if err.phase == .type then rejectAfter typing err else throw err : CheckM α).run s = _ at h
  split at h
  · unfold rejectAfter at h
    obtain ⟨_,_,_,thrown⟩ := bind_success h
    cases thrown
  · cases h

/-- A `ref` binding to a call with releases around it, given the accepted
binding to the call: the binding's target is checked as the call is, with
its releases, in a quiet state outside instantiation in which the borrows
of the call survive its before-call releases and the releases after it are
of destructible places. The binding keeps the shape of the state that the
binding to the call leaves. -/
theorem refDecl_wrapped (p : Program) (sig : FunDecl) (x : Name) (s mid : State) (c : Expr)
    (pre early post : List Place) (notPlace : ∀ q, c ≠ .place q) (plain : ∀ op a b, c ≠ .binary op a b)
    (bound : (checkSimple p sig (.refDecl x c)).run s = .ok ((),mid))
    (ready : ∀ r typed, (refTarget p sig.name c).run s = .ok (r,typed) →
      Silent typed ∧ typed.phase ≠ .inst ∧
      (∃ start, Same typed start ∧ (checkPreCall p c pre none).run typed = .ok ((),start)) ∧
      ∀ q ∈ early ++ post, Legal p typed q) :
    ∃ out, Same mid out ∧
      (checkSimple p sig (.refDecl x (withDropsOf c pre early post))).run s = .ok ((),out) := by
  unfold checkSimple at bound ⊢
  dsimp only at bound ⊢
  have getS : (get : CheckM State).run s = .ok (s,s) := rfl
  rw [bind_value getS] at bound ⊢
  by_cases dup : (s.vars.any fun v => v.name == x) = true
  · rw [ite_eq_left dup] at bound
    obtain ⟨_,_,typing,_⟩ := bind_success bound
    exact absurd typing (typedFirst_throw _ _ _ _ _)
  rw [ite_eq_right dup] at bound ⊢
  obtain ⟨r,typed,target,rest⟩ := bind_success bound
  obtain ⟨quiet,phase,entered,eligible⟩ := ready r typed target
  obtain ⟨out,same,wrapped⟩ :=
    refTarget_wrapped p sig.name none s typed c pre early post r notPlace plain target quiet phase entered eligible
  rw [bind_value wrapped]
  obtain ⟨sub,afterSub,subs,rest⟩ := bind_success rest
  obtain ⟨sub',ks,ko⟩ := refSubscripts_agrees same p c
  rw [ks] at subs
  cases subs
  rw [refSubscripts_withDropsOf p c pre early post notPlace,bind_value ko]
  obtain ⟨tmp,afterTmp,tmps,rest⟩ := bind_success rest
  obtain ⟨tmp',ts,to⟩ := tempOrigin_agrees same p true c
  rw [ts] at tmps
  cases tmps
  rw [tempOrigin_withDropsOf,bind_value to]
  cases rest
  refine ⟨_,?_,rfl⟩
  obtain ⟨aligned,fields⟩ := same
  refine ⟨?_,?_⟩
  · simp only [Aligned,List.map_cons]; rw [aligned]
  · cases typed; cases out
    simp only [State.mk.injEq] at fields
    obtain ⟨-,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := fields
    rfl
end MojoGrimoire.Check.TypeCleanup
