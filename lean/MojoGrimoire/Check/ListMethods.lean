import MojoGrimoire.Check.ElementRead
import MojoGrimoire.Check.Stmt
import MojoGrimoire.Check.ListElementWrite

/-! A method on a named list uses a
variable receiver and scalar arguments. Neither its returned value nor
its receiver contributes a reference origin. -/

namespace MojoGrimoire.Check
open MojoGrimoire.Core TypeCleanup

/-- An ordinary variable receiver has no indices to check. -/
theorem checkExprAs_methodVar (prog : Program) (ref : Bool) (x name : Name) (args : List Expr) :
    checkExprAs prog ref (.method (.var x) name args) = (do
      let t ← placeTy prog (.var x)
      let sig ← calledMethodSig prog t name args.length (typeArgs prog args)
      let r ← methodCall prog ref (.var x) t name args sig (ownArgs prog args) fun fit =>
        checkArgs prog fit name (if t matches .struct _ then .call else .value) sig.params args sig.params.length args.length
      if let .struct s := t then instCall prog (methodCallee s name)
      pure r) := by
  rw [checkExprAs, checkIndices_var]
  rfl

/-- When the root variable holds a list and a built-in method's signature
is found, checking its expression runs that list method's check. -/
theorem checkExprAs_listRoot {prog : Program} {s : State} {x name : Name} {v : VarState} {u : Ty}
    {args : List Expr} {sig : Signature} (ref : Bool)
    (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u)
    (known : methodSig prog (.list u) name args.length = .ok sig) :
    (checkExprAs prog ref (.method (.var x) name args)).run s =
      (methodCall prog ref (.var x) (.list u) name args sig (ownArgs prog args) fun fit =>
        checkArgs prog fit name .value sig.params args sig.params.length args.length).run s := by
  have t : (placeTy prog (.var x)).run s = .ok (.list u, s) := list ▸ placeTy_found found
  rw [checkExprAs_methodVar, bind_value t]
  simp only [calledMethodSig, known, pure_bind]
  rw [bind_pure]
  rfl

/-- The receiver of a list mutation is borrowed mutably. Its arguments,
none of them an operator's operand, a wrapped literal or a transfer, are
checked before rechecking the receiver and recording the call's changes. -/
theorem methodCall_listRoot (prog : Program) (ref : Bool) (x name : Name) (args : List Expr)
    (u r : Ty) (params : List Param) (generic : Bool) (typing : CheckM Unit)
    (check : Fit → CheckM (List (List Place × Nat))) (notOperator : BinOp.ofMethod name = none)
    (noDrops : ∀ e ∈ args, ∀ inner pre early post, e ≠ .withDrops inner pre early post)
    (noTransfer : ∀ e ∈ args, ∀ p, e ≠ .transfer p) :
    methodCall prog ref (.var x) (.list u) name args
      ⟨some ⟨.mutable, "self", .list u⟩, params, r, none, generic⟩ typing check = (do
      let fit := if overloaded (.list u) name then Fit.overload name else .call
      let recv ← passedPlace prog .mutable (.var x)
      let locs ← methodLocs prog (.list u) name params args
      let (k, ks) ← callOrder typing (arityMisfit fit name params.length args.length) (recv :: locs) do
        deferMatch (misfitRest typing (check fit)) (passPlace prog fit name .mutable (.list u) (.var x))
        let k ← mark
        pure (k, ← check fit)
      recheckLocs prog (([.var x], k) :: ks)
      recheckLiterals prog args (ks.map (·.2))
      for q in ← changedArgs prog (⟨.mutable, "self", .list u⟩ :: params) (.place (.var x) :: args) do changePlace prog q
      pure r) := by
  have misfit : seqCallMisfit prog (.list u) name args = pure none := by
    unfold seqCallMisfit
    rw [notOperator]
  unfold methodCall
  rw [methodArgLocs_plain prog (.list u) name params args rfl, refResult_none _ _ _ rfl, misfit, forM_checkArgLiteralDrops_other prog args noDrops,
    consumedArgs_of_noTransfer params args noTransfer]
  rfl

/-- A read or owned actual records no change to a caller place. -/
theorem changedArgs_readOwned (prog : Program) :
    ∀ (params : List Param) (args : List Expr),
      (∀ prm ∈ params, prm.conv = .read ∨ prm.conv = .owned) →
      changedArgs prog params args = pure []
  | [], args, _ => changedArgs_nil prog args
  | prm :: prms, [], _ => changedArgs_cons_nil prog prm prms
  | prm :: prms, a :: args, conventions => by
    rw [changedArgs_cons, changedArgs_readOwned prog prms args (fun p mem => conventions p (.tail _ mem))]
    rcases conventions prm (.head _) with h | h <;> simp [h]


/-- A list method of an absent variable fails when resolving its receiver. -/
theorem checkExprAs_methodVarMissing {prog : Program} {s : State} {x name : Name} (ref : Bool) (args : List Expr)
    (missing : s.vars.find? (·.name == x) = none) :
    (checkExprAs prog ref (.method (.var x) name args)).run s = .error (.unknownVariable x) := by
  rw [checkExprAs_methodVar, placeTy_var, bind_assoc, StateT.run_bind, lookup_run, missing]
  rfl


/-- Checking a list mutation for effect uses the same result check as
reading it. Neither built-in signature names a reference origin. -/
theorem checkExprAs_listEffect {prog : Program} {s : State} {x name : Name} (ref : Bool) (args : List Expr)
    (method : name = "append" ∨ name = "pop")
    (list : ∀ v, s.vars.find? (·.name == x) = some v → ∃ u, v.ty = .list u) :
    (if ref then locateResult prog (.method (.var x) name args) else checkExprAs prog false (.method (.var x) name args)).run s =
      (checkExprAs prog ref (.method (.var x) name args)).run s := by
  cases ref
  · rfl
  rw [ite_eq_left rfl, locateResult, checkRefCall, checkIndices_var]
  simp only [pure_bind]
  cases found : s.vars.find? (·.name == x) with
  | none =>
    rw [checkExprAs_methodVarMissing true args found]
    rw [placeTy_var, bind_assoc, StateT.run_bind, lookup_run, found]
    rfl
  | some v =>
    obtain ⟨u, ty⟩ := list v found
    have read : (placeTy prog (.var x)).run s = .ok (.list u, s) := ty ▸ placeTy_found found
    rw [checkExprAs_methodVar, bind_value read, bind_value read]
    obtain ⟨sig, known, origin⟩ : ∃ sig, methodSig prog (.list u) name args.length = .ok sig ∧ sig.origin = none := by
      rcases method with rfl | rfl <;> cases args <;> exact ⟨_, rfl, rfl⟩
    simp only [calledMethodSig, known, pure_bind]
    rw [← origin]

/-- A list method of known result signature returns no reference when
that signature has no origin. -/
theorem tempOrigin_listMethod {prog : Program} {s : State} {x name : Name} {v : VarState} {u : Ty}
    {args : List Expr} {sig : Signature} (found : s.vars.find? (·.name == x) = some v)
    (list : v.ty = .list u) (known : methodSig prog (.list u) name args.length = .ok sig) (origin : sig.origin = none) :
    (tempOrigin prog false (.method (.var x) name args)).run s = .ok (false, s) := by
  obtain ⟨self, params, t, os, generic⟩ := sig
  dsimp only at origin
  subst os
  have ty : (placeTy prog (.var x)).run s = .ok (.list u, s) := list ▸ placeTy_found found
  rw [tempOrigin]
  have noRef : (tryCatch (do pure (methodSig prog (← placeTy prog (.var x)) name args.length).toOption)
      fun _ => pure none).run s = .ok (some ⟨self, params, t, none, generic⟩, s) := by
    change Except.tryCatch ((do pure (methodSig prog (← placeTy prog (.var x)) name args.length).toOption : CheckM _).run s) _ = _
    rw [bind_value ty, known]
    rfl
  rw [bind_value noRef]
  rfl

/-- In a method expression statement, the setter check is vacuous. -/
theorem checkSimple_methodExpr (prog : Program) (sig : FunDecl) (x name : Name) (args : List Expr) :
    checkSimple prog sig (.expr (.method (.var x) name args)) = (do
      let dead := (← deadCall prog (.method (.var x) name args)).isSome
      let _ ← if dead then locateResult prog (.method (.var x) name args)
        else checkExprAs prog false (.method (.var x) name args)
      if ← tempOrigin prog false (.method (.var x) name args) then
        throw (CheckError.notAPlace name)) := rfl


/-- Assigning a list method's result to a whole local cannot invalidate
the destination, because its shape has no element step. -/
theorem checkConstructed_listMethodRoot {prog : Program} {s : State} {x recv name : Name}
    {old receiver : VarState} {u : Ty} {args : List Expr} {sig : Signature}
    (target : s.vars.find? (·.name == x) = some old)
    (source : s.vars.find? (·.name == recv) = some receiver) (list : receiver.ty = .list u)
    (targetDirect : ∀ os m sub tmp, old.access ≠ .alias os m sub tmp)
    (receiverDirect : ∀ os m sub tmp, receiver.access ≠ .alias os m sub tmp)
    (known : methodSig prog (.list u) name args.length = .ok sig)
    (changed : changedArgs prog sig.allParams (.place (.var recv) :: args) = pure [.var recv])
    (borrowed : borrowingArgs prog sig.allParams (.place (.var recv) :: args) = [.place (.var recv)]) :
    (checkConstructed prog (.var x) (.method (.var recv) name args)).run s = .ok ((), s) := by
  have ty : (placeTy prog (.var recv)).run s = .ok (.list u, s) := list ▸ placeTy_found source
  have dst := resolvePlace_local (p := .var x) target targetDirect
  have value := resolvePlace_local (p := .var recv) source receiverDirect
  have getState : (get : CheckM State).run s = .ok (s, s) := rfl
  unfold checkConstructed
  dsimp only
  rw [bind_value ty, known]
  dsimp only
  split
  · rename_i build
    rw [changed, pure_bind, bind_value ty, known]
    dsimp only
    simp only [build, ↓reduceIte, borrowed, pure_bind]
    rw [bind_value getState, dst]
    simp only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind]
    rw [value]
    simp [shapeOf_var, invalidates]
    rfl
  · rename_i build
    rw [pure_bind, bind_value ty, known]
    dsimp only
    simp only [build, Bool.false_eq_true, ↓reduceIte, pure_bind]
    rw [bind_value getState]
    rfl


/-- A list method is checked the same way when its value is assigned to
a local. The assignment's destination affects other expression forms. -/
theorem checkExprAs_methodRootModes (prog : Program) (recv name x : Name) (args : List Expr) :
    checkExprAs prog false (.method (.var recv) name args) false (some (.var x)) =
      checkExpr prog (.method (.var recv) name args) := by
  unfold checkExpr
  rw [checkExprAs, checkExprAs]

end MojoGrimoire.Check
