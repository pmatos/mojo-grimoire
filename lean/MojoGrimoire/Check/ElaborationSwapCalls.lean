import MojoGrimoire.Check.ElaborationSwapBase
import MojoGrimoire.Check.Methods
import MojoGrimoire.Check.PlaceCases
import MojoGrimoire.Check.PrintDrops

/-!
The checks of a call that do not check its operands read only the
declarations of the program: passing an argument, releasing what dies at
the call, loading the subscripts read late among its arguments, finishing
it, and choosing and typing a method. So each is the same action under
the elaborated program as under the source program (#38).
-/

namespace MojoGrimoire.Check.SwapPreservation

open MojoGrimoire.Core MojoGrimoire.Elab DeclPreservation StoragePreservation

theorem refResult_eq (p : Program) (asRef : Bool) (sig : Signature) (args : List Expr) :
    refResult (elabProgram p) asRef sig args = refResult p asRef sig args := by
  simp only [refResult, requireImplicitCopy_eq]

theorem returnsRef_eq (p : Program) (e : Expr) : returnsRef (elabProgram p) e = returnsRef p e := by
  unfold returnsRef; split <;> simp only [callSig_eq, placeTy_eq, methodSig_eq]

theorem copiesRef_eq (p : Program) (e : Expr) : copiesRef (elabProgram p) e = copiesRef p e := by
  simp only [copiesRef, methodRef, callSig_eq, placeTy_eq, methodSig_eq]

theorem deadCall_eq (p : Program) : (e : Expr) → deadCall (elabProgram p) e = deadCall p e
  | .call .. | .method .. => by simp only [deadCall, callSig_eq, placeTy_eq, methodSig_eq]
  | .withDrops e _ _ _ => by simp only [deadCall]; exact deadCall_eq p e
  | .int _ | .bool _ | .str _ | .place _ | .transfer _ | .copy _ | .unary .. | .binary .. | .list ..
  | .listInit .. | .temp .. | .funRef _ | .callValue .. => rfl

theorem valueArg_eq (p : Program) (rest : Option (CheckError → CheckM Unit)) (e : Expr) (fit : Fit) (t : Ty)
    (check : Bool → CheckM Ty) (retry : CheckM Bool) :
    valueArg (elabProgram p) rest e fit t check retry = valueArg p rest e fit t check retry := by
  simp only [valueArg, resultArg, copiesRef_eq, requireImplicitCopy_eq]

theorem rejectIntElem_eq (p : Program) (q : Place) (check : CheckM Unit) :
    rejectIntElem (elabProgram p) q check = rejectIntElem p q check := by
  simp only [rejectIntElem, intIndexed_eq, placeTy_eq]

theorem calleeBody_eq (p : Program) (f : Name) : calleeBody (elabProgram p) f = calleeBody p f := by
  simp only [calleeBody, findFun_eq, findStruct_eq, Option.isSome_map]
  cases findStruct p f with
  | none => rfl
  | some sd => cases h : sd.init <;> simp [elabStruct, h]

theorem instCall_eq (p : Program) (f : Name) : instCall (elabProgram p) f = instCall p f := by
  simp only [instCall, calleeBody_eq]

theorem passIntElem_eq (p : Program) (fit : Fit) (prm : Param) (q : Place) :
    passIntElem (elabProgram p) fit prm q = passIntElem p fit prm q := by
  simp only [passIntElem, StoragePreservation.readPlace_eq]

theorem recheckIntElemArgs_eq (p : Program) :
    (prms : List Param) → (args : List Expr) → (marks : List (List Place × Nat)) →
      recheckIntElemArgs (elabProgram p) prms args marks = recheckIntElemArgs p prms args marks
  | prm :: prms, a :: args, (_, k) :: marks => by
    simp only [recheckIntElemArgs, recheckIntElemArgs_eq p prms args marks, intElemBool_eq,
      StoragePreservation.requireUnchanged_eq]
  | [], _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => by simp only [recheckIntElemArgs]

theorem expectCopyArg_eq (p : Program) (fit : Fit) (callee : Name) (t u : Ty) :
    expectCopyArg (elabProgram p) fit callee t u = expectCopyArg p fit callee t u := by
  unfold expectCopyArg
  rw [findStruct_eq]
  cases findStruct p callee <;> simp [elabStruct]

theorem passPlace_eq (p : Program) (fit : Fit) (callee : Name) (c : Conv) (t : Ty) (q : Place) :
    passPlace (elabProgram p) fit callee c t q = passPlace p fit callee c t q := by
  simp only [passPlace, expectCopyArg_eq, StoragePreservation.readPlace_eq, StoragePreservation.copyPlace_eq]

theorem passPlaceArg_eq (p : Program) (fit : Fit) (callee : Name) (prm : Param) (q : Place) :
    passPlaceArg (elabProgram p) fit callee prm q = passPlaceArg p fit callee prm q := by
  simp only [passPlaceArg, intElemBool_eq, passIntElem_eq, passPlace_eq]

theorem typeFirst_eq (p : Program) (f : Name) (recv : CheckM Unit) (rest : List (Expr × CheckM Ty)) :
    typeFirst (elabProgram p) f recv rest = typeFirst p f recv rest := by
  simp only [typeFirst, callSig_eq, copyingOf_eq]

theorem funTy_elabFun (p : Program) (fd : FunDecl) : funTy (elabFun p fd) = funTy fd := by
  simp [funTy, funSig, FunDecl.resultOut, elabFun]

theorem funRefTy_eq (p : Program) (f : Name) : funRefTy (elabProgram p) f = funRefTy p f := by
  simp only [funRefTy, findFun_eq, instCall_eq]
  cases findFun p f <;> simp [funTy_elabFun]

theorem valueAt_eq (p : Program) (t : Ty) (e : Expr) (value : CheckM Ty) :
    valueAt (elabProgram p) t e value = valueAt p t e value := by
  cases e <;> simp only [valueAt, funRefTy_eq]

theorem funRefAt_eq (p : Program) (f : Name) (target : Option Place) :
    funRefAt (elabProgram p) f target = funRefAt p f target := by
  cases target <;> simp only [funRefAt, funRefTy_eq, valueAt_eq, placeTy_eq]

theorem passExprArg_eq (p : Program) (fit : Fit) (callee : Name) (prm : Param) (e : Expr)
    (check : Bool → CheckM Ty) (mutableTransfer typing : CheckM Unit)
    (rest : Option (CheckError → CheckM Unit)) :
    passExprArg (elabProgram p) fit callee prm e check mutableTransfer typing rest =
      passExprArg p fit callee prm e check mutableTransfer typing rest := by
  simp only [passExprArg, locOf_eq, notPlaceError_eq, returnsRef_eq, lateLocs_eq, passedByValue_eq, valueArg_eq, valueAt_eq]

theorem passTransferArg_eq (p : Program) (fit : Fit) (callee : Name) (prm : Param) (q : Place)
    (origin indices : CheckM Unit) (rest : Option (CheckError → CheckM Unit)) :
    passTransferArg (elabProgram p) fit callee prm q origin indices rest =
      passTransferArg p fit callee prm q origin indices rest := by
  simp only [passTransferArg, requireTransferable_eq]

theorem cleanup_eq (p : Program) :
    (∀ e, getterHasCleanup (elabProgram p) e = getterHasCleanup p e) ∧
      ∀ es, gettersHaveCleanup (elabProgram p) es = gettersHaveCleanup p es := by
  apply getterHasCleanup.mutual_induct
  · intro f args _ _ _ ih; simp only [getterHasCleanup, lateGetter_eq, ih]
  · intro f args ih; simp only [getterHasCleanup, lateGetter_eq, ih]
  · intro a ih; simp only [getterHasCleanup, ih]
  · intro _ _; simp only [getterHasCleanup]
  · intro t h1 h2 h3 h4
    rw [getterHasCleanup.eq_def, getterHasCleanup.eq_def]
    split <;> first | rfl | (exfalso; solve_by_elim)
  · simp only [gettersHaveCleanup]
  · intro e es ih rest; simp only [gettersHaveCleanup, ih, rest]

theorem gettersHaveCleanup_eq (p : Program) (es : List Expr) :
    gettersHaveCleanup (elabProgram p) es = gettersHaveCleanup p es := (cleanup_eq p).2 es

theorem endDrops_eq (p : Program) (ps : List Place) (t : Ty) (target : Option Place) :
    endDrops (elabProgram p) ps t target = endDrops p ps t target := by
  simp only [endDrops, StoragePreservation.readPlace_eq, checkPartEnd_eq, dropCall, placeTy_eq, destructorOf_elabProgram,
    checkDrop_eq]

theorem getterOperand_eq (p : Program) (e : Expr) : getterOperand (elabProgram p) e = getterOperand p e := by
  unfold getterOperand; split <;> simp only [lateGetter_eq]

theorem readCaptured_eq (p : Program) (e : Expr) : readCaptured (elabProgram p) e = readCaptured p e := by
  simp only [readCaptured, locsOf_eq, StoragePreservation.readPlace_eq]

theorem readBorrowingArgs_eq (p : Program) (params : List Param) (args : List Expr) (replaced : List Place) :
    readBorrowingArgs (elabProgram p) params args replaced = readBorrowingArgs p params args replaced := by
  simp only [readBorrowingArgs, readCaptured_eq, locsOf_eq, passedByValue_eq]

theorem checkPreCall_eq (p : Program) (e : Expr) (pre : List Place) (target : Option Place) :
    checkPreCall (elabProgram p) e pre target = checkPreCall p e pre target := by
  simp only [checkPreCall, endDrops_eq, callSig_eq, readBorrowingArgs_eq, placeTy_eq, methodSig_eq]

theorem checkPrintLiteralDrops_eq (p : Program) :
    checkPrintLiteralDrops (elabProgram p) = checkPrintLiteralDrops p := by
  funext e
  cases e with
  | withDrops inner pre early post =>
    cases inner with
    | list t es => simp only [checkPrintLiteralDrops.eq_def, checkPreCall_eq, endDrops_eq]
    | _ => simp [checkPrintLiteralDrops.eq_def]
  | int _ | bool _ | str _ | place _ | transfer _ | copy _ | call _ _ | method _ _ _
  | unary _ _ | binary _ _ _ | list _ _ | listInit _ _ | temp _ _ | funRef _ | callValue _ _ _ =>
    simp [checkPrintLiteralDrops.eq_def]

theorem checkCleanup_eq (p : Program) (e : Expr) (late : Bool) (target : Option Place) (pre post : List Place)
    (inner : Bool → CheckM Ty) :
    checkCleanup (elabProgram p) e late target pre post inner = checkCleanup p e late target pre post inner := by
  simp only [checkCleanup, lateGetter_eq, checkPreCall_eq, endDrops_eq]

theorem rank_eq (p : Program) (order : LoadOrder) (i : Nat) (e : Expr) :
    order.rank (elabProgram p) i e = order.rank p i e := by
  simp only [LoadOrder.rank, getterOperand_eq]

theorem callLoadOrder_eq (p : Program) (callee : Name) (ps : List Param) :
    callLoadOrder (elabProgram p) callee ps = callLoadOrder p callee ps := by
  simp only [callLoadOrder, findStruct_eq]
  cases findStruct p callee with
  | none => rfl
  | some sd => cases h : sd.init <;> simp [elabStruct, h]

attribute [local congr] List.forIn'_congr

theorem loads_eq (p : Program) :
    (∀ prm e, checkGetterLoad (elabProgram p) prm e = checkGetterLoad p prm e) ∧
      ∀ es order, checkGetterLoads (elabProgram p) es order = checkGetterLoads p es order := by
  apply checkGetterLoad.mutual_induct p
  all_goals intros
  · rw [checkGetterLoad.eq_def, checkGetterLoad.eq_def]
    simp_all [lateGetter_eq, callSig_eq, callLoadOrder_eq, checkPreCall_eq, endDrops_eq, lift]
  · rw [checkGetterLoad.eq_def, checkGetterLoad.eq_def]
    simp_all [lateGetter_eq, readCaptured_eq]
  · rw [checkGetterLoad.eq_def, checkGetterLoad.eq_def]
    simp_all [lateGetter_eq, callSig_eq, callLoadOrder_eq, lift]
  · rw [checkGetterLoad.eq_def, checkGetterLoad.eq_def]
    simp_all [lateGetter_eq, readCaptured_eq]
  all_goals first
    | (rw [checkGetterLoad.eq_def, checkGetterLoad.eq_def]
       split <;> first | (exfalso; solve_by_elim) | simp_all [readCaptured_eq, StoragePreservation.readPlace_eq])
    | (rw [checkGetterLoads.eq_def, checkGetterLoads.eq_def]
       simp (disch := assumption) only [rank_eq, readBorrowingArgs_eq, *])

theorem checkGetterLoads_eq (p : Program) (es : List Expr) (order : LoadOrder) :
    checkGetterLoads (elabProgram p) es order = checkGetterLoads p es order := (loads_eq p).2 es order

theorem finishGetterLoads_eq (p : Program) (es : List Expr) (order : LoadOrder) (t : Ty) :
    finishGetterLoads (elabProgram p) es order t = finishGetterLoads p es order t := by
  simp only [finishGetterLoads, gettersHaveCleanup_eq, checkGetterLoads_eq]

theorem checkArgLiteralDrops_eq (p : Program) (e : Expr) :
    checkArgLiteralDrops (elabProgram p) e = checkArgLiteralDrops p e := by
  cases e with
  | withDrops inner pre early post =>
    cases inner <;> simp [checkArgLiteralDrops, checkPreCall_eq, endDrops_eq]
  | _ => rfl

theorem forM_checkArgLiteralDrops_eq (p : Program) (args : List Expr) :
    args.forM (checkArgLiteralDrops (elabProgram p)) = args.forM (checkArgLiteralDrops p) := by
  congr 1
  funext e
  exact checkArgLiteralDrops_eq p e

theorem finishCall_eq (p : Program) (asRef late : Bool) (callee : Name) (sig : Signature)
    (args : List Expr) (marks : List (List Place × Nat)) :
    finishCall (elabProgram p) asRef late callee sig args marks = finishCall p asRef late callee sig args marks := by
  simp only [finishCall, recheckArgs_eq, lateGetter_eq, finishGetterLoads_eq, callLoadOrder_eq,
    forM_checkArgLiteralDrops_eq, changedArgs_eq, changePlace_eq, markMoved_eq, instCall_eq,
    recheckIntElemArgs_eq, refResult_eq]

theorem checkValueCall_eq (p : Program) (asRef late : Bool) (t : Ty) (c : Expr) (args : List Expr)
    (callee : CheckM Ty) (typing own : CheckM Unit)
    (check : List Param → Nat → Nat → CheckM (List (List Place × Nat))) :
    checkValueCall (elabProgram p) asRef late t c args callee typing own check =
      checkValueCall p asRef late t c args callee typing own check := by
  simp only [checkValueCall, locationArgs_eq, finishCall_eq]

theorem hasMethod_eq (p : Program) (t : Ty) (m : Name) : hasMethod (elabProgram p) t m = hasMethod p t m := by
  cases t with
  | struct s =>
    simp only [hasMethod, findStruct_eq]
    cases findStruct p s <;> simp [findMethod_eq]
  | _ => rfl

theorem structMethod_eq (p : Program) (s m : Name) :
    (findStruct (elabProgram p) s).bind (findMethod · m) =
      ((findStruct p s).bind (findMethod · m)).map (elabFun p) := by
  rw [findStruct_eq]; cases findStruct p s <;> simp [findMethod_eq]

theorem invertible_eq (p : Program) (t : Ty) : invertible (elabProgram p) t = invertible p t := by
  cases t with
  | struct s =>
    simp only [invertible, structMethod_eq]
    cases (findStruct p s).bind (findMethod · "__invert__") <;> rfl
  | _ => rfl

theorem invertTy_eq (p : Program) (t : Ty) : invertTy (elabProgram p) t = invertTy p t := by
  cases t with
  | struct s =>
    simp only [invertTy]
    rw [structMethod_eq p s "__invert__"]
    cases h : (findStruct p s).bind (findMethod · "__invert__") with
    | none => rfl
    | some fd => rfl
  | _ => rfl

theorem testResultTy_eq (p : Program) : (e : Expr) → testResultTy (elabProgram p) e = testResultTy p e
  | .withDrops e _ _ _ => testResultTy_eq p e
  | .call f _ => by simp only [testResultTy, callSig_eq, invertTy_eq p]
  | .int _ | .bool _ | .str _ | .place _ | .transfer _ | .copy _ | .method _ _ _
  | .unary _ _ | .binary _ _ _ | .list _ _ | .listInit _ _ | .temp _ _ | .funRef _ | .callValue _ _ _ => rfl

attribute [local simp] placeTy_eq callSig_eq methodSig_eq invertTy_eq testResultTy_eq in
theorem form_eq (p : Program) :
    (∀ e, operandTy.formTy (elabProgram p) e = operandTy.formTy p e) ∧
      ∀ u es, operandTy.sameTy (elabProgram p) u es = operandTy.sameTy p u es := by
  apply operandTy.formTy.mutual_induct
  all_goals intros
  all_goals first
    | (simp_all [operandTy.formTy, operandTy.sameTy]; done)
    | (rw [operandTy.formTy.eq_def, operandTy.formTy.eq_def]
       split <;> first | rfl | (exfalso; solve_by_elim) | simp_all)

theorem formTy_eq (p : Program) (e : Expr) : operandTy.formTy (elabProgram p) e = operandTy.formTy p e :=
  (form_eq p).1 e

theorem operandTy_eq (p : Program) (e : Expr) : operandTy (elabProgram p) e = operandTy p e := by
  simp only [operandTy, formTy_eq]

theorem lacks_eq (p : Program) (m : Name) (t : Option Ty) : lacks (elabProgram p) m t = lacks p m t := by
  cases t <;> simp only [lacks, hasMethod_eq]

theorem missingGetter_eq (p : Program) (r : List Name) (t : Option Ty) :
    missingGetter (elabProgram p) r t = missingGetter p r t := by
  cases t with
  | none => rw [missingGetter_none, missingGetter_none]
  | some t =>
    rw [missingGetter_some, missingGetter_some]
    simp only [hasMethod_eq, lacks_eq, structMisfit_eq]

theorem rejectMissingGetter_eq (p : Program) (t : Option Ty) :
    rejectMissingGetter (elabProgram p) t = rejectMissingGetter p t := by
  simp only [rejectMissingGetter, missingGetter_eq]

theorem unaryMisfit_eq (p : Program) (op : UnOp) (t : Option Ty) :
    unaryMisfit (elabProgram p) op t = unaryMisfit p op t := by
  simp only [unaryMisfit, lacks_eq]

theorem unaryOperandMisfit_eq (p : Program) (op : UnOp) (a : Expr) (t : Option Ty) :
    unaryOperandMisfit (elabProgram p) op a t = unaryOperandMisfit p op a t := by
  cases op <;> simp only [unaryOperandMisfit, unaryMisfit_eq, invertible_eq p]

theorem throughGetter_eq (p : Program) : (q : Place) → throughGetter (elabProgram p) q = throughGetter p q
  | .var _ => rfl
  | .field q _ | .transferred q => by simp only [throughGetter, throughGetter_eq p q]
  | .index q _ => by simp only [throughGetter, placeTy_eq, hasMethod_eq, throughGetter_eq p q]

theorem seqCallMisfit_eq (p : Program) (t : Ty) (m : Name) (args : List Expr) :
    seqCallMisfit (elabProgram p) t m args = seqCallMisfit p t m args := by
  unfold seqCallMisfit
  split
  · simp only [operandTy_eq]
  · rfl

theorem fillLoc_eq (p : Program) (a : Expr) : fillLoc (elabProgram p) a = fillLoc p a := by
  cases a <;> simp only [fillLoc, passedPlace_eq, possibleLocation_eq, placeShape_eq]

theorem genericLocs_eq (p : Program) (t : Ty) (m : Name) (args : List Expr) :
    genericLocs (elabProgram p) t m args = genericLocs p t m args := by
  have value : byValueIn (elabProgram p) = byValueIn p := funext (byValueIn_eq p)
  have fill : fillLoc (elabProgram p) = fillLoc p := funext (fillLoc_eq p)
  unfold genericLocs resizesByValue
  rw [value, fill]

theorem methodLocs_eq (p : Program) (t : Ty) (m : Name) (ps : List Param) (args : List Expr) :
    methodLocs (elabProgram p) t m ps args = methodLocs p t m ps args := by
  simp only [methodLocs, locationArgs_eq, genericLocs_eq]

theorem methodArgLocs_eq (p : Program) (t : Ty) (m : Name) (params : List Param) (args : List Expr) :
    methodArgLocs (elabProgram p) t m params args = methodArgLocs p t m params args := by
  simp only [methodArgLocs, locationArgs_eq, genericLocs_eq]

theorem methodCall_eq (p : Program) (asRef : Bool) (q : Place) (t : Ty) (m : Name) (args : List Expr)
    (sig : Signature) (typing : CheckM Unit) (check : Fit → CheckM (List (List Place × Nat))) :
    methodCall (elabProgram p) asRef q t m args sig typing check = methodCall p asRef q t m args sig typing check := by
  unfold methodCall
  rw [methodArgLocs_eq]
  simp only [structMisfit_eq, passPlace_eq, recheckLocs_eq, recheckLiterals_eq, forM_checkArgLiteralDrops_eq,
    gettersHaveCleanup_eq, checkGetterLoads_eq, StoragePreservation.readPlace_eq, transferPlace_eq,
    markMoved_eq, changedArgs_eq,
    changePlace_eq, refResult_eq, passedByValue_eq, passedPlace_eq, seqCallMisfit_eq]

theorem methodUnaryTy_eq (p : Program) (op : UnOp) (a : Expr) (t : Ty) :
    methodUnaryTy (elabProgram p) op a t = methodUnaryTy p op a t := by
  simp only [methodUnaryTy, invertTy_eq p, unaryMisfit_eq]

theorem lenCall_eq (p : Program) (args : List Expr) (typing : CheckM Unit) (reading : CheckM Ty) :
    lenCall (elabProgram p) args typing reading = lenCall p args typing reading := by
  simp only [lenCall, operandTy_eq, deadValue, deadCall_eq]

theorem rejectNoneCopy_eq (p : Program) (q : Place) (typing : CheckM Unit) :
    rejectNoneCopy (elabProgram p) q typing = rejectNoneCopy p q typing := by
  simp only [rejectNoneCopy, placeTy_eq]

theorem rejectCalledVar_eq (p : Program) (f : Name) (typing : CheckM Unit) :
    rejectCalledVar (elabProgram p) f typing = rejectCalledVar p f typing := by
  simp only [rejectCalledVar, lacks_eq]

theorem calledMethodSig_eq (p : Program) (t : Ty) (m : Name) (n : Nat) (typing : CheckM Unit) :
    calledMethodSig (elabProgram p) t m n typing = calledMethodSig p t m n typing := by
  simp only [calledMethodSig, methodSig_eq, lacks_eq, fieldOf_eq]

end MojoGrimoire.Check.SwapPreservation
