import MojoGrimoireProofs.Check.ElementRead
import MojoGrimoire.Check.Stmt
import MojoGrimoireProofs.Check.ListElementWrite

/-! A method on a named list uses a
variable receiver and scalar arguments. Neither its returned value nor
its receiver contributes a reference origin. -/

namespace MojoGrimoire.Check
open MojoGrimoire.Core TypeCleanup

/-- What the checker asks of the name of a list method before it treats it
as any other: it is no operator, slice or constructor, and none of the
methods that compare, copy or loop over elements. -/
structure PlainListMethod (name : Name) : Prop where
  notOperator : BinOp.ofMethod name = none
  slice : sliced name = none
  store : storeOf name = none
  init : (name == "__init__") = false
  index : (listMethodName name == "index") = false
  moves : (name == "$moveIterator") = false
  sized : (name == "resize" || name == "_unchecked_grow") = false
  copies : (name == "_unchecked_grow" || name == "__reversed__") = false
  compares : (listMethodName name == "index" || name == "count" || name == "__contains__") = false
  changes : changesView name = false
  equality : (listEquality? name).isSome = false
  search : searchMethods.contains (listMethodName name) = false
  fit : ∀ u, indexFit (callFit (.list u) name) = false

theorem append_plain : PlainListMethod "append" := by constructor <;> first | decide +kernel | exact fun _ => rfl

theorem pop_plain : PlainListMethod "pop" := by constructor <;> first | decide +kernel | exact fun _ => rfl

/-- The signature of `append` on a list. -/
theorem methodSig_append (prog : Program) (u : Ty) (n : Nat) :
    methodSig prog (.list u) "append" n =
      .ok ⟨some ⟨.mutable, "self", .list u⟩, [⟨.owned, "value", u⟩], .noneType, none, false⟩ := by
  have bound : misbinding? "append" = none := by decide +kernel
  have copies : ("append" == "resize" || (extendSpanLength "append").isSome || (sliced "append").any (·.strided)) = false := by
    decide +kernel
  simp only [methodSig, bound, listMethod, copies]
  rfl

/-- The signature of `pop` on a list, with no index or with one. -/
theorem methodSig_pop (prog : Program) (u : Ty) (n : Nat) :
    methodSig prog (.list u) "pop" n =
      .ok ⟨some ⟨.mutable, "self", .list u⟩, if n = 0 then [] else [⟨.read, "i", .int⟩], u, none, true⟩ := by
  have bound : misbinding? "pop" = none := by decide +kernel
  have copies : ("pop" == "resize" || (extendSpanLength "pop").isSome || (sliced "pop").any (·.strided)) = false := by
    decide +kernel
  cases n <;> simp only [methodSig, bound, listMethod, copies] <;> rfl

/-- A list of `Int`s or `Bool`s holds nothing of a type parameter, so nothing is unproven of its elements. -/
theorem lacksEvidence_scalar (prog : Program) {u : Ty} (scalar : u = .int ∨ u = .bool) (name : Name) (n : Nat) :
    lacksEvidence prog (.list u) name n = false := by
  have held : heldTypes prog 4 (.list u) = [u] := by rcases scalar with rfl | rfl <;> rfl
  simp only [lacksEvidence, held]
  rcases scalar with rfl | rfl <;> cases askedTrait? _ name n <;> rfl

/-- When the root variable holds a list and a built-in method's signature
is found, checking its expression runs that list method's check. -/
theorem checkExprAs_listRoot {prog : Program} {s : State} {x name : Name} {v : VarState} {u : Ty}
    {args : List Expr} {sig : Signature} (ref : Bool) (plain : PlainListMethod name)
    (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u)
    (known : methodSig prog (.list u) name args.length = .ok sig) :
    (checkExprAs prog ref (.method (.var x) name args)).run s =
      (do
        checkOptions prog (methodCallee (typeName (.list u)) name) args
        let sig ← settledSig prog sig (some (.var x)) args
        methodCall prog ref (.var x) (.list u) name args sig (ownArgs prog args) fun fit =>
          checkArgs prog fit name .value sig.params args sig.params.length args.length).run s := by
  have t : (placeTy prog (.var x)).run s = .ok (.list u, s) := list ▸ placeTy_found found
  have init : listInitElem (.list u) name = none := by
    unfold listInitElem
    split
    · next eq => cases eq; exact absurd plain.init (by decide)
    · rfl
  have resolved (typing : CheckM Unit) : resolveMethodArgs prog (.list u) name args typing = pure sig := by
    simp only [resolveMethodArgs, plain.init, calledMethodSig, known]
    rfl
  have search : searchMisfit prog (.list u) name args = pure none := by
    simp only [searchMisfit, searchedElem?, plain.search, Bool.not_false, ite_true]
  have after : afterMethod prog (.list u) (.var x) name = pure () := by
    simp only [afterMethod, plain.store]
    rfl
  rw [checkExprAs]
  unfold checkMethodCall
  rw [bind_value (rejectLackedCall_found prog name found), checkIndices_var, pure_bind, bind_value t, init]
  simp only [resolved, search, rejectMisfit, after, pure_bind, id]
  simp only [bind_pure]
  rfl

/-- The receiver of a list mutation is borrowed mutably. Its arguments,
none of them an operator's operand, a wrapped literal or a transfer, are
checked before rechecking the receiver and recording the call's changes. -/
theorem methodCall_listRoot (prog : Program) (ref : Bool) (x name : Name) (args : List Expr)
    (u r : Ty) (params : List Param) (generic : Bool) (typing : CheckM Unit)
    (check : Fit → CheckM (List (List Place × Nat))) (plain : PlainListMethod name)
    (noMethod : calleeMethod name = none) (element : holdsPointer u = false)
    (evidence : lacksEvidence prog (.list u) name args.length = false)
    (leads : ∀ p ∈ params, reachesNothing p.ty = true) (unbound : refOrigins prog name = []) (clean : gettersHaveCleanup prog args = false)
    (noDrops : ∀ e ∈ args, ∀ inner pre early post, e ≠ .withDrops inner pre early post)
    (taken : takenArgs params args = []) :
    methodCall prog ref (.var x) (.list u) name args
      ⟨some ⟨.mutable, "self", .list u⟩, params, r, none, generic⟩ typing check = (do
      let fit := callFit (.list u) name
      let recv ← passedPlace prog .mutable (.var x)
      let locs ← locationArgs prog params args
      callOrder typing (arityMisfit fit name params.length args.length) (recv :: locs) (do
        deferMatch (misfitRest typing (check fit)) (passPlace prog fit name .mutable (.list u) (.var x))
        let k ← mark
        pure (k, ← check fit)) fun (k, ks) => do
        checkRaises false
        let _ ← (do recheckLocs prog (([.var x], k) :: ks); recheckLiterals prog args (ks.map (·.2)))
        leaveEdge
        recordCall prog false name (.place (.var x) :: args)
          (.arguments (⟨.mutable, "self", .list u⟩ :: params) false)
          (← changedArgs prog (⟨.mutable, "self", .list u⟩ :: params) (.place (.var x) :: args))
        recheckIntElemArgs prog params args ks
        pure r) := by
  have again : readAgain true (.list u) name = true := rfl
  have target : readTarget (.list u) name ref = pure () := by simp [readTarget, isPointer, pointerTy?]
  have misfit : seqCallMisfit prog (.list u) name args = pure none := by
    simp [seqCallMisfit, plain.notOperator, sliceMisfit, plain.slice]
  have range : rangeType? (.list u) = none := rfl
  have elements : elementMisfit prog (.list u) name = false := by
    simp only [elementMisfit, plain.equality, plain.copies, plain.compares]
    rfl
  have locs : methodArgLocs prog (.list u) name params args = locationArgs prog params args := by
    simp [methodArgLocs, indexParams, genericIndex, genericLocs, resizesByValue, plain.sized]
  have got {α : Type} (k : CheckM α) : (do let _ ← (get : CheckM State); k) = k := rfl
  have copied : copiedReceiver ⟨some ⟨.mutable, "self", .list u⟩, params, r, none, generic⟩
      ⟨.mutable, "self", .list u⟩ args = pure () := rfl
  have view : (isView (.list u) && changesView name) = false := by rw [plain.changes, Bool.and_false]
  have kept : consumedReceiver .mutable (.var x) = none := rfl
  have evaluated : receiverEvaluated (.var x) name = true := by
    rw [receiverEvaluated, bne, plain.init]
    rfl
  have whole : passedByValue prog ⟨.mutable, "self", .list u⟩ = false := passedByValue_mutable prog rfl
  have key : methodKey (.list u) name = name := rfl
  have list : reachesNothing (.list u) = true := by simp [reachesNothing, holdsPointer, element]
  have reached := reachedCall_plain prog list name ⟨some ⟨.mutable, "self", .list u⟩, params, r, none, generic⟩
    leads rfl (.var x) args
  have pointed (e : Expr) : pointerLocs prog ⟨.mutable, "self", .list u⟩ e = pure [] :=
    pointerLocs_plain prog (reachesNothing_plain list) e
  unfold methodCall
  simp only [evidence, key, pointed, ite_self, boundFit_plain unbound, sharedLocs_plain ((originKey_other noMethod).symm ▸ unbound), structMisfit, misfit, range, elements, locs, clean, taken, plain.index, plain.moves, plain.equality, Bool.and_false, got, view, kept, copied,
    refResult_none prog ref args (sig := ⟨some ⟨.mutable, "self", .list u⟩, params, r, none, generic⟩) rfl,
    evaluated, whole, again, target, forM_checkArgLiteralDrops_other prog args noDrops, rejectMisfit, pure_bind, reached,
    prepareArgs_plain prog (fun p mem => reachesNothing_plain (leads p mem)), List.append_nil,
    Option.isNone_none, Option.isSome_none, Bool.false_and, Bool.or_false, Bool.true_or,
    Bool.true_and, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, List.forIn_nil,
    List.cons_append, List.nil_append, bind_assoc]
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
    ∃ err, (checkExprAs prog ref (.method (.var x) name args)).run s = .error err := by
  rw [checkExprAs]
  unfold checkMethodCall
  rcases rejectLackedCall_cases prog s x name with ⟨err, h⟩ | h
  · exact ⟨err, by rw [StateT.run_bind, h]; rfl⟩
  · refine ⟨unknownName x, ?_⟩
    rw [bind_value h, checkIndices_var, pure_bind, placeTy_var, bind_assoc, StateT.run_bind, lookup_run, missing]
    rfl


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

/-- A list method whose signature has no origin gives a value that a
statement may drop, checked as any other. The setter check is vacuous. -/
theorem checkSimple_methodExpr {prog : Program} {s : State} {x name : Name} {args : List Expr} (fd : FunDecl)
    (list : ∀ v, s.vars.find? (·.name == x) = some v → ∃ u sig, v.ty = .list u ∧
      methodSig prog (.list u) name args.length = .ok sig ∧ sig.origin = none) :
    (checkSimple prog fd (.expr (.method (.var x) name args))).run s = (do
      let _ ← checkExprAs prog false (.method (.var x) name args)
      if ← tempOrigin prog false (.method (.var x) name args) then
        throw (CheckError.notAPlace name)).run s := by
  have dead : (deadCall prog (.method (.var x) name args)).run s = .ok (none, s) := by
    rw [deadCall]
    cases found : s.vars.find? (·.name == x) with
    | none =>
      have ty : (placeTy prog (.var x)).run s = .error (unknownName x) := by
        rw [placeTy_var, StateT.run_bind, lookup_run, found]
        rfl
      have signature : (tryCatch (do pure (methodSig prog (← placeTy prog (.var x)) name args.length).toOption)
          fun _ => pure none : CheckM (Option Signature)).run s = .ok (none, s) := by
        change Except.tryCatch ((do pure (methodSig prog (← placeTy prog (.var x)) name args.length).toOption : CheckM _).run s) _ = _
        rw [StateT.run_bind, ty]
        rfl
      rw [bind_value signature]
      rfl
    | some v =>
      obtain ⟨u, sig, list, known, origin⟩ := list v found
      have ty : (placeTy prog (.var x)).run s = .ok (.list u, s) := list ▸ placeTy_found found
      have signature : (tryCatch (do pure (methodSig prog (← placeTy prog (.var x)) name args.length).toOption)
          fun _ => pure none : CheckM (Option Signature)).run s = .ok (some sig, s) := by
        change Except.tryCatch ((do pure (methodSig prog (← placeTy prog (.var x)) name args.length).toOption : CheckM _).run s) _ = _
        rw [bind_value ty, known]
        rfl
      rw [bind_value signature]
      simp only [Option.bind_some, Signature.ownedOrigin_none origin]
      rfl
  have setter : checkSetter prog (.method (.var x) name args) = pure () := rfl
  unfold checkSimple
  dsimp only
  rw [setter, pure_bind, bind_value dead]
  rfl

/-- A list method is checked the same way when its value is assigned to
a local. The assignment's destination affects other expression forms. -/
theorem checkExprAs_methodRootModes (prog : Program) (recv name x : Name) (args : List Expr) :
    checkExprAs prog false (.method (.var recv) name args) false (some (.var x)) =
      checkExpr prog (.method (.var recv) name args) := by
  unfold checkExpr
  rw [checkExprAs, checkExprAs]

end MojoGrimoire.Check
