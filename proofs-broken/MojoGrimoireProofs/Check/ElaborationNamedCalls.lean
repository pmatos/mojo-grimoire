import MojoGrimoireProofs.Check.ElaborationCallSlots

/-!
The expression returned by the actual last-use pass for a free call or
a method on plain named inputs. Post-operand storage supplies readable
whole owned values to end and readable captures to borrow.
-/

namespace MojoGrimoire.Check.CallLive

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallBorrow

/-- Named operands contain no pending getter to release a copy. -/
theorem copyDrops_places (ctx : Ctx) (src : Expr) (args : List Name) (pre : List Place) :
    copyDrops ctx src (places args) pre = [] := by
  simp [copyDrops,places,loadsGetter,isGetter]

/-- Validate the actual lowered free call from its original result and the storage
conditions on its directly named operands. -/
theorem checked_call (ctx : Ctx) (top : Bool) (f : Name) (sig : Signature) (args : List Name)
    (after : List Place) (s mid : State) (asRef : Bool) (t : Ty) (callee : callSig ctx.prog f = .ok sig)
    (normal : ∀ x ∈ args, ctx.sl.of (.var x) = [.var x]) (unique : ctx.owned.Nodup)
    (value : (checkExprAs ctx.prog asRef (.call f (places args))).run s = .ok (t,mid)) (phase : mid.phase ≠ .inst)
    (dying : ∀ x ∈ args, .var x ∈ ctx.owned → .var x ∉ after → Ready (.var x) mid)
    (borrowed : ∀ prm x, (prm,x) ∈ sig.params.zip args → passedByValue ctx.prog prm = false → prm.conv ≠ .out → wholeBinding x mid) :
    ∃ out, Consumed (elabExpr ctx top (.call f (places args)) after).dropped mid out ∧
      (checkExprAs ctx.prog asRef (elabExpr ctx top (.call f (places args)) after).out).run s = .ok (t,out) := by
  let e := Expr.call f (places args)
  let modes := sig.params.map (passedByValue ctx.prog)
  let d := opDrops ctx.owned (directArgs ctx (places args) modes) after
  let ops := elabOps ctx (places args) d.2.2 []
  have lookup : callModes ctx.prog f = modes := by simp [callModes,callee,modes]
  have eligible := call_available ctx args modes after mid normal unique dying
  have borrow := call_pre ctx.prog mid f (places args) sig d.1 callee
    ⟨(List.nodup_append.mp eligible.1).1,fun q h => eligible.2 q (List.mem_append_left _ h)⟩ phase
    (retained_arguments ctx sig.params args after mid normal borrowed)
  obtain ⟨due,out,shape,frame,valid⟩ := opAt_with_pre ctx ctx.prog top e e ops.uses d.1 d.2.1 [] ops.transferred s mid asRef none t
    (by intro _ _ _ wrong; dsimp [e] at wrong; cases wrong) value eligible phase borrow
  have unchanged := op_args ctx args d.2.2 []
  have opsOut : ops.out = places args := unchanged.1
  have opsDrops : ops.dropped = [] := unchanged.2
  simp only [List.append_nil] at shape
  rw [elabExpr.eq_1,lookup]
  have goneEmpty : transferredArgs ctx.sl false sig.params (places args) = [] := transferredArgs_places ctx.sl false sig.params args
  have noDiff (ls : List Place) : diff ls [] = ls := by apply List.filter_eq_self.mpr; simp
  have unionNil (ls : List Place) : union ls [] = ls := by simp [union]
  have emptyUnion (ls : List Place) : union [] ls = ls := by simp [union]
  simp only [callee,goneEmpty,noDiff,unionNil,emptyUnion,copyDrops_places,List.flatten_nil]
  change ∃ _, Consumed (Elaborated.opAt ctx top e (.call f ops.out) ops.uses d.1 d.2.1 ops.dropped ops.transferred).dropped mid _ ∧ _
  rw [opsOut,opsDrops]
  exact ⟨out,shape ▸ frame,valid⟩

/-- Validate the actual lowered method call, using its resolved receiver type
and treating the receiver as the first argument for its borrowing convention. -/
theorem checked_method (ctx : Ctx) (top : Bool) (receiver method : Name) (ty : Ty) (sig : Signature) (self : Param) (args : List Name)
    (after : List Place) (s mid : State) (asRef : Bool) (result : Ty)
    (selfParam : sig.self = some self) (receiverTy : ctx.env.lookup receiver = some ty)
    (binding : (visible receiver mid).map VarState.ty = some ty) (callee : methodSig ctx.prog ty method args.length = .ok sig)
    (normal : ∀ x ∈ receiver :: args, ctx.sl.of (.var x) = [.var x]) (unique : ctx.owned.Nodup)
    (value : (checkExprAs ctx.prog asRef (.method (.var receiver) method (places args))).run s = .ok (result,mid)) (phase : mid.phase ≠ .inst)
    (dying : ∀ x ∈ receiver :: args, .var x ∈ ctx.owned → .var x ∉ after → Ready (.var x) mid)
    (borrowed : ∀ prm x, (prm,x) ∈ sig.allParams.zip (receiver :: args) → passedByValue ctx.prog prm = false → prm.conv ≠ .out → wholeBinding x mid) :
    let actual := elabExpr ctx top (.method (.var receiver) method (places args)) after
    ∃ out, Consumed actual.dropped mid out ∧ (checkExprAs ctx.prog asRef actual.out).run s = .ok (result,out) := by
  let names := receiver :: args
  let modes := sig.allParams.map (passedByValue ctx.prog)
  let d := opDrops ctx.owned (directArgs ctx (places names) modes) after
  let ops := elabOps ctx (places args) d.2.2 []
  have arity : (places args).length = args.length := by simp [places]
  have target : methodSig ctx.prog ty method (places args).length = .ok sig := arity ▸ callee
  have lookup : methodModes ctx.prog ctx.env (.var receiver) method (places args).length = (passedByValue ctx.prog self,sig.params.map (passedByValue ctx.prog)) := by
    simp [methodModes,placeTyOf,receiverTy,target,Except.toOption,selfParam]
  have inputsEq : directOf ctx (.place (.var receiver)) (passedByValue ctx.prog self) :: directArgs ctx (places args) (sig.params.map (passedByValue ctx.prog)) =
      directArgs ctx (places names) modes := by
    simp [names,modes,Signature.allParams,selfParam,places,directArgs,lateValue]
  have gone (part : Bool) : consumedSlot ctx (.var receiver) method (places args).length part = [] := by
    simp [consumedSlot,placeTyOf,receiverTy,target,Except.toOption,selfParam,consumedReceiver]
  have eligible := call_available ctx names modes after mid normal unique dying
  obtain ⟨preState,startDrops,release⟩ := method_pre ctx.prog mid receiver method (places args) sig ty d.1 binding target
    ⟨(List.nodup_append.mp eligible.1).1,fun q h => eligible.2 q (List.mem_append_left _ h)⟩ phase
    (retained_arguments ctx sig.allParams names after mid normal borrowed)
  let e := Expr.method (.var receiver) method (places args)
  let uses := union (MojoGrimoire.Elab.uses ctx.sl (.place (.var receiver))) ops.uses
  obtain ⟨due,out,shape,frame,valid⟩ := opAt_with_pre ctx ctx.prog top e e uses d.1 d.2.1 [] ops.transferred s mid asRef none result
    (by intro _ _ _ wrong; dsimp [e] at wrong; cases wrong) value eligible phase ⟨preState,startDrops,release⟩
  have unchanged := op_args ctx args d.2.2 []
  have opsOut : ops.out = places args := unchanged.1
  have opsDrops : ops.dropped = [] := unchanged.2
  simp only [List.append_nil] at shape
  dsimp only
  rw [elabExpr.eq_2]
  have noDiff (ls : List Place) : diff ls [] = ls := by apply List.filter_eq_self.mpr; simp
  have unionNil (ls : List Place) : union ls [] = ls := by simp [union]
  have emptyUnion (ls : List Place) : union [] ls = ls := by simp [union]
  have noMoves : transferredIn ctx (.place (.var receiver)) = [] := rfl
  have margs : transferredArgs ctx.sl false sig.params (places args) = [] := transferredArgs_places ctx.sl false sig.params args
  simp [lookup,inputsEq,gone,emptyUnion,noDiff,noMoves,unionNil,placeTyOf,receiverTy,target,Except.toOption,margs,copyDrops_places]
  change ∃ z, Consumed (Elaborated.opAt ctx top e (.method (.var receiver) method ops.out) uses d.1 d.2.1 ops.dropped ops.transferred).dropped mid z ∧ _
  rw [opsOut,opsDrops]
  exact ⟨out,shape ▸ frame,valid⟩

end MojoGrimoire.Check.CallLive
