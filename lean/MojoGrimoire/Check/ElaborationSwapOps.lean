import MojoGrimoire.Check.ElaborationSwapCalls
import MojoGrimoire.Check.Expr

/-!
The checks of operators, of the elements of literals and of the arguments
of `range` read only the declarations of the program, given the checks of
their operands. So each is the same action under the elaborated program
as under the source program, given the same checks of the operands (#38).
-/

namespace MojoGrimoire.Check.SwapPreservation

open MojoGrimoire.Core MojoGrimoire.Elab DeclPreservation StoragePreservation

theorem operandTy_fun (p : Program) : operandTy (elabProgram p) = operandTy p := funext (operandTy_eq p)

attribute [local simp] operandTy_fun passedByValue_eq placeTy_eq callSig_eq methodSig_eq copyingOf_eq findStruct_eq lacks_eq
  operandTy_eq hasMethod_eq passPlace_eq locOf_eq recheckPlaces_eq recheckLiterals_eq

theorem passLeft_eq (p : Program) (self : Param) (callee : Name) (a : Expr) (t : Ty) (before after : State) :
    passLeft (elabProgram p) self callee a t before after = passLeft p self callee a t before after := by
  unfold passLeft; split <;> simp

theorem testOperand_eq (p : Program) (s : Name) (e : Expr) (isLeft : Bool) (pass : Option (Ty × State × State)) :
    testOperand (elabProgram p) s e isLeft pass = testOperand p s e isLeft pass := by
  unfold testOperand
  rw [structMethod_eq]
  simp only [structMisfit_eq]
  cases (findStruct p s).bind (findMethod · "__bool__") with
  | none => rfl
  | some fd => simp [elabFun, testOperand.resultIsBool, passLeft_eq]

theorem leftConvention_eq (p : Program) (same : Bool) (ta : Ty) :
    leftConvention (elabProgram p) same ta = leftConvention p same ta := by
  unfold leftConvention; split
  · rw [structMethod_eq]; cases (findStruct p _).bind (findMethod · "__bool__") <;> rfl
  · rfl

theorem sameTest_eq (p : Program) (op : BinOp) (a b : Expr) (ta : Ty) :
    sameTest (elabProgram p) op a b ta = sameTest p op a b ta := by
  unfold sameTest; split <;> simp only [structMethod_eq, Option.isSome_map]

theorem lackingTy_eq (p : Program) (formTy : Expr → CheckM (Option Ty)) (e : Expr) :
    lackingTy (elabProgram p) formTy e = lackingTy p formTy e := by
  have lacking : lackingTy.lacking (elabProgram p) = lackingTy.lacking p := by
    funext t; simp [lackingTy.lacking]
  have candidate : lackingTy.candidate (elabProgram p) formTy = lackingTy.candidate p formTy := by
    funext e
    induction e using lackingTy.candidate.induct <;>
      (rw [lackingTy.candidate.eq_def, lackingTy.candidate.eq_def]
       first | simp_all | (split <;> first | (exfalso; solve_by_elim) | simp_all))
  simp only [lackingTy, candidate, lacking]

theorem leftLacks_eq (p : Program) (op : BinOp) (a : Expr) :
    leftLacks (elabProgram p) op a = leftLacks p op a := by
  simp [leftLacks, lackingTy_eq]

theorem leftTest_eq (p : Program) (op : BinOp) (a : Expr) (ta : Ty) (same : Bool) (before afterLeft : State) :
    leftTest (elabProgram p) op a ta same before afterLeft = leftTest p op a ta same before afterLeft := by
  simp [leftTest, testOperand_eq]

theorem copiedLate_eq (p : Program) (same : Bool) (ta : Ty) :
    copiedLate (elabProgram p) same ta = copiedLate p same ta := by
  unfold copiedLate; split <;> simp only [structMethod_eq, Option.any_map] <;> rfl

theorem copiedValue_eq (p : Program) : (e : Expr) → copiedValue (elabProgram p) e = copiedValue p e
  | .withDrops e .. => by simp only [copiedValue, copiedValue_eq p e]
  | .place _ | .call .. | .method .. | .int _ | .bool _ | .str _ | .transfer _ | .copy _ | .unary ..
  | .binary .. | .list .. | .listInit .. | .temp .. => by simp [copiedValue]

theorem binaryMisfit_eq (p : Program) (op : BinOp) (ta tb : Option Ty) :
    binaryMisfit (elabProgram p) op ta tb = binaryMisfit p op ta tb := by
  simp [binaryMisfit]

theorem methodBinaryTy_eq (p : Program) (op : BinOp) (ta tb : Ty) :
    methodBinaryTy (elabProgram p) op ta tb = methodBinaryTy p op ta tb := by
  simp [methodBinaryTy, binaryMisfit_eq]

theorem checkedBinaryTy_eq (p : Program) (op : BinOp) (a b : Expr) (ta tb : Ty) (ka kb : Nat) :
    checkedBinaryTy (elabProgram p) op a b ta tb ka kb = checkedBinaryTy p op a b ta tb ka kb := by
  simp [checkedBinaryTy, methodBinaryTy_eq, testOperand_eq]

theorem operandFit_eq (p : Program) (op : BinOp) (e : Expr) (t : Option Ty) (left : Bool) :
    operandFit (elabProgram p) op e t left = operandFit p op e t left := by
  unfold operandFit; split <;> simp only [operandTy_fun]

theorem heldCopy_eq (p : Program) (e : Expr) : heldCopy (elabProgram p) e = heldCopy p e := by
  simp [heldCopy]

theorem keepsBefore_eq (p : Program) (op : BinOp) (a b : Expr) :
    keepsBefore (elabProgram p) op a b = keepsBefore p op a b := by
  simp [keepsBefore, heldCopy_eq, operandFit_eq]

theorem before_operandMisfit_eq (p : Program) (op : BinOp) (a b : Expr) :
    Before.operandMisfit (elabProgram p) op a b = Before.operandMisfit p op a b := by
  have lacking : lackingTy (elabProgram p) (operandTy p) = lackingTy p (operandTy p) :=
    funext (lackingTy_eq p _)
  simp [Before.operandMisfit, lacking, binaryMisfit_eq]

theorem operandMisfit_eq (p : Program) (op : BinOp) (a b : Expr) :
    operandMisfit (elabProgram p) op a b = operandMisfit p op a b := by
  simp [operandMisfit, keepsBefore_eq, before_operandMisfit_eq, operandFit_eq, binaryMisfit_eq]

theorem byRef_eq (p : Program) (op : BinOp) (e other : Expr) (left : Bool) :
    byRef (elabProgram p) op e other left = byRef p op e other left := by
  simp [byRef, Before.byRef, keepsBefore_eq, operandFit_eq]

theorem rightParamOf_eq (p : Program) (op : BinOp) (a b : Expr) :
    rightParamOf (elabProgram p) op a b = rightParamOf p op a b := by
  simp [rightParamOf, keepsBefore_eq]

theorem checkLogicTemps_eq (p : Program) (op : BinOp) (lhs rhs : Expr) (pre post : List Place) (right : CheckM Ty) :
    checkLogicTemps (elabProgram p) op lhs rhs pre post right = checkLogicTemps p op lhs rhs pre post right := by
  simp only [checkLogicTemps, endDrops_eq]

theorem checkBinaryTemps_eq (p : Program) (original : Expr) (check : Bool → (CheckM Ty → CheckM Ty) → CheckM Ty) :
    checkBinaryTemps (elabProgram p) original check = checkBinaryTemps p original check := by
  have logic : checkLogicTemps (elabProgram p) = checkLogicTemps p := by
    funext op lhs rhs pre post right; exact checkLogicTemps_eq p op lhs rhs pre post right
  simp only [checkBinaryTemps, logic, endDrops_eq, finishGetterLoads_eq]

theorem convertedConstraint_eq (p : Program) (op : BinOp) (a b : Expr) :
    convertedConstraint (elabProgram p) op a b = convertedConstraint p op a b := by
  simp [convertedConstraint, heldCopy_eq, operandFit_eq]

theorem conversionConstraint_eq (p : Program) (op : BinOp) (a b : Expr) (typeA typeB : CheckM Ty) :
    conversionConstraint (elabProgram p) op a b typeA typeB =
      conversionConstraint p op a b typeA typeB := by
  simp only [conversionConstraint, convertedConstraint_eq]

theorem heldLeft_eq (p : Program) (op : BinOp) (a b : Expr) (typeA typeB : CheckM Ty) :
    heldLeft (elabProgram p) op a b typeA typeB = heldLeft p op a b typeA typeB := by
  simp [heldLeft, heldCopy_eq, operandFit_eq, conversionConstraint_eq]

theorem readsSelf_eq (p : Program) (op : BinOp) (a : Expr) : readsSelf (elabProgram p) op a = readsSelf p op a := by
  simp [readsSelf]

theorem boolRhsMisfit_eq (p : Program) (op : BinOp) (a b : Expr) :
    boolRhsMisfit (elabProgram p) op a b = boolRhsMisfit p op a b := by
  simp [boolRhsMisfit]

theorem checkBinary_eq (p : Program) (op : BinOp) (a b : Expr) (typeA typeB : CheckM Ty)
    (checkA checkB : Bool → CheckM Ty) (ownA : CheckM Unit) (argB : Fit → Param → CheckM Unit)
    (rightTemps : CheckM Ty → CheckM Ty) :
    checkBinary (elabProgram p) op a b typeA typeB checkA checkB ownA argB rightTemps =
      checkBinary p op a b typeA typeB checkA checkB ownA argB rightTemps := by
  unfold checkBinary
  simp only [heldLeft_eq, leftLacks_eq, operandMisfit_eq, boolRhsMisfit_eq, leftTest_eq,
    rightParamOf_eq, readsSelf_eq, byRef_eq, operandTy_fun, operandFit_eq, copiedValue_eq, requireImplicitCopy_eq,
    sameTest_eq, copiedLate_eq, structMisfit_eq, leftConvention_eq, checkedBinaryTy_eq, returnsRef_eq]

theorem checkIterableElems_eq (p : Program) (u : Ty) (misfit : CheckError) {r : List Expr}
    (check : Below Expr Ty r) : (es : List Expr) → (h : sizeOf es ≤ sizeOf r) →
      checkIterableElems (elabProgram p) u misfit check es h = checkIterableElems p u misfit check es h
  | [], _ => by simp only [checkIterableElems]
  | e :: es, h => by
    have rest := checkIterableElems_eq p u misfit check es (by below_bound h)
    cases e with
    | list t es' =>
      cases t with
      | unknown =>
        have inner := checkIterableElems_eq p u misfit check es' (by below_bound h)
        simp only [checkIterableElems, inner, rest, iterableLiteralTy_eq, lateLocs_eq]
      | _ => simp only [checkIterableElems, rest, lateLocs_eq]
    | _ => simp only [checkIterableElems, rest, lateLocs_eq]
termination_by es => sizeOf es

theorem intMisfit_eq (p : Program) {r : List Expr} (typePlace : Below Place Unit r) (check : Below Expr Ty r) :
    (es : List Expr) → (h : sizeOf es ≤ sizeOf r) →
      intMisfit (elabProgram p) typePlace check es h = intMisfit p typePlace check es h
  | [], _ => by simp only [intMisfit]
  | e :: es, h => by
    have rest := intMisfit_eq p typePlace check es (by below_bound h)
    cases e with
    | list t es' =>
      cases t with
      | int =>
        have inner := intMisfit_eq p typePlace check es' (by below_bound h)
        simp only [intMisfit, inner, rest]
      | _ => simp only [intMisfit, rest]
    | place q => simp only [intMisfit, rest, placeTy_eq]
    | _ => simp only [intMisfit, rest]
termination_by es => sizeOf es

theorem readIntElems_eq (p : Program) {r : List Expr} (check : Below Expr Ty r) :
    (es : List Expr) → (h : sizeOf es ≤ sizeOf r) →
      readIntElems (elabProgram p) check es h = readIntElems p check es h
  | [], _ => by simp only [readIntElems]
  | .list .int [] :: es, h => by simp only [readIntElems, readIntElems_eq p check es (by below_bound h)]
  | .list .int (x :: y :: zs) :: es, h => by
    simp only [readIntElems, readIntElems_eq p check es (by below_bound h),
      readIntElems_eq p check (x :: y :: zs) (by below_bound h)]
  | .list .int [_] :: es, h | .list .unknown _ :: es, h
  | .int _ :: es, h | .bool _ :: es, h | .str _ :: es, h | .place _ :: es, h | .transfer _ :: es, h
  | .copy _ :: es, h | .call .. :: es, h | .method .. :: es, h | .unary .. :: es, h
  | .binary .. :: es, h | .listInit .. :: es, h | .withDrops .. :: es, h | .temp .. :: es, h
  | .list .bool _ :: es, h | .list .str _ :: es, h | .list .noneType _ :: es, h
  | .list (.struct _) _ :: es, h | .list (.list _) _ :: es, h | .list (.array ..) _ :: es, h => by
    simp only [readIntElems, readIntElems_eq p check es (by below_bound h), lateLocs_eq]
termination_by es => sizeOf es

theorem rejectIntElems_eq (p : Program) (fit : Fit) (es : List Expr) (typePlace : Below Place Unit es)
    (check : Below Expr Ty es) :
    rejectIntElems (elabProgram p) fit es typePlace check = rejectIntElems p fit es typePlace check := by
  simp only [rejectIntElems, rejectIntLiteral_eq, intMisfit_eq, readIntElems_eq]

theorem readRangeArgs_eq (p : Program) {r : List Expr} (checkIndices : Below Place Unit r) (check : Below Expr Ty r) :
    (as : List Expr) → (h : sizeOf as ≤ sizeOf r) →
      readRangeArgs (elabProgram p) checkIndices check as h = readRangeArgs p checkIndices check as h
  | [], _ => by simp only [readRangeArgs]
  | .list .unknown es :: as, h | .list .int es@([]) :: as, h => by
    simp only [readRangeArgs, readRangeArgs_eq p checkIndices check as (by below_bound h),
      readRangeArgs_eq p checkIndices check es (by below_bound h)]
  | .list .int (x :: y :: zs) :: as, h => by
    simp only [readRangeArgs, readRangeArgs_eq p checkIndices check as (by below_bound h),
      readRangeArgs_eq p checkIndices check (x :: y :: zs) (by below_bound h)]
  | .place _ :: as, h => by
    simp only [readRangeArgs, readRangeArgs_eq p checkIndices check as (by below_bound h), StoragePreservation.readPlace_eq]
  | .list .int [_] :: as, h
  | .int _ :: as, h | .bool _ :: as, h | .str _ :: as, h | .transfer _ :: as, h
  | .copy _ :: as, h | .call .. :: as, h | .method .. :: as, h | .unary .. :: as, h
  | .binary .. :: as, h | .listInit .. :: as, h | .withDrops .. :: as, h | .temp .. :: as, h
  | .list .bool _ :: as, h | .list .str _ :: as, h | .list .noneType _ :: as, h
  | .list (.struct _) _ :: as, h | .list (.list _) _ :: as, h | .list (.array ..) _ :: as, h => by
    simp only [readRangeArgs, readRangeArgs_eq p checkIndices check as (by below_bound h), lateLocs_eq]
termination_by as => sizeOf as

theorem readInitReceiver_eq (p : Program) (q : Place) :
    readInitReceiver (elabProgram p) q = readInitReceiver p q := by
  simp only [readInitReceiver, StoragePreservation.readPlace_eq]

theorem checkListSource_eq (p : Program) (u : Ty) (method : Bool) (e : Expr)
    (checkIndices : (q : Place) → sizeOf q < sizeOf e → CheckM Unit)
    (typeArg : (a : Expr) → sizeOf a < sizeOf e → CheckM Ty)
    (check : (a : Expr) → sizeOf a ≤ sizeOf e → Bool → CheckM Ty) :
    checkListSource (elabProgram p) u method e checkIndices typeArg check =
      checkListSource p u method e checkIndices typeArg check := by
  unfold checkListSource
  simp only [placeTy_eq, iterableFits_eq, StoragePreservation.readPlace_eq, locOf_eq, iterableLiteralTy_eq, checkIterableElems_eq,
    builtinRange_eq, endDrops_eq, rangeList_eq, readRangeArgs_eq, changedArgs_eq, changePlace_eq]

end MojoGrimoire.Check.SwapPreservation
