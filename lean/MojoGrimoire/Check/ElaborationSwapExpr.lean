import MojoGrimoire.Check.ElaborationSwapStep

/-!
The expression checker, `checkExprAs`, is the same action under the
elaborated program as under the source program, on every expression and
every state, and so is each function of its mutual block (#38). Each
reads only the declarations of the program, which elaboration keeps,
never the bodies, which are all that elaboration rewrites. The proof is the induction of
`MojoGrimoire.Check.SwapPreservation.SwapBelow`.
-/

namespace MojoGrimoire.Check.SwapPreservation

open MojoGrimoire.Core MojoGrimoire.Elab DeclPreservation StoragePreservation

theorem expr_step (p : Program) (asRef : Bool) (e : Expr) (late : Bool) (target : Option Place)
    (scalarArg : Bool) (h : SwapBelow p (5 * sizeOf e)) :
    checkExprAs (elabProgram p) asRef e late target scalarArg = checkExprAs p asRef e late target scalarArg := by
  cases e <;> first
    | (rw [checkExprAs.eq_def, checkExprAs.eq_def]; done)
    | (rw [checkExprAs.eq_def, checkExprAs.eq_def]; dsimp only
       try simp only [callSig_eq, findStruct_eq, locationArgs_eq, finishCall_eq, rejectCalledVar_eq, typeFirst_eq,
         lenCall_eq, StoragePreservation.readPlace_eq, locOf_eq, Option.isSome_map, usePlace_eq, transferPlace_eq, rejectNoneCopy_eq,
         requireCopyable_eq, unaryOperandMisfit_eq, operandTy_eq, methodUnaryTy_eq, placeTy_eq, calledMethodSig_eq,
         methodCall_eq, instCall_eq, checkBinaryTemps_eq, checkBinary_eq, declarableTy_eq, typeError_eq,
         firstElemLocs_eq,
         recheckLocs_eq, recheckPlaces_eq, recheckLiterals_eq, checkPrintLiteralDrops_eq, finishGetterLoads_eq, rejectIntElems_eq, literalElem_eq, iterableFits_eq,
         iterableLiteralTy_eq, checkIterableElems_eq, builtinRange_eq, endDrops_eq, rangeList_eq,
         readRangeArgs_eq, changedArgs_eq, changePlace_eq, checkCleanup_eq, resolveCallee_eq,
         lateResolution_eq, checkValueCall_eq, funRefAt_eq]
       repeat' split
       all_goals try (injections; done)
       all_goals simp (disch := swap_bound) only [h.typePlace, h.typeArg, h.typeArgs, h.ownArgs, h.printArgs, h.checkArgs,
         h.checkIndices, h.requireOwnOrigin, h.lenLiteral, h.literalElems, h.checkOperands, h.checkArg, h.expr,
         rejectTypeName_eq])

/-- Every function of the expression checker's mutual block agrees under
the elaborated program on every argument of measure below `n`, for every
`n`. -/
theorem swapBelow (p : Program) (n : Nat) : SwapBelow p n := by
  induction n using Nat.strongRecOn with
  | ind n ih => exact {
      expr := fun asRef e late target scalarArg hb => expr_step p asRef e late target scalarArg (ih _ hb)
      typeArg := fun e hb => typeArg_step p e (ih _ hb)
      typeArgs := fun es hb => typeArgs_step p es (ih _ hb)
      ownArgs := fun es hb => ownArgs_step p es (ih _ hb)
      printArg := fun e hb => printArg_step p e (ih _ hb)
      printArgs := fun es hb => printArgs_step p es (ih _ hb)
      literalElems := fun es hb => literalElems_step p es (ih _ hb)
      lenLiteral := fun es hb => lenLiteral_step p es (ih _ hb)
      lenFirst := fun e hb => lenFirst_step p e (ih _ hb)
      checkOperands := fun es hb => checkOperands_step p es (ih _ hb)
      checkIndices := fun q hb => checkIndices_step p q (ih _ hb)
      indicesOf := fun typed q hb => indicesOf_step p typed q (ih _ hb)
      checkIndex := fun base i hb => checkIndex_step p base i (ih _ hb)
      requireOwnOrigin := fun q hb => requireOwnOrigin_step p q (ih _ hb)
      typePlace := fun q hb => typePlace_step p q (ih _ hb)
      checkArgs := fun fit callee load prms args k m hb => checkArgs_step p fit callee load prms args k m (ih _ hb)
      checkArg := fun fit callee prm load e rest hb => checkArg_step p fit callee prm load e rest (ih _ hb) }

/-- The expression checker is the same action under the elaborated
program as under the source program. -/
theorem checkExprAs_eq (p : Program) (asRef : Bool) (e : Expr) (late : Bool) (target : Option Place)
    (scalarArg : Bool) :
    checkExprAs (elabProgram p) asRef e late target scalarArg = checkExprAs p asRef e late target scalarArg :=
  (swapBelow p (5 * sizeOf e + 1)).expr asRef e late target scalarArg (by omega)

theorem checkExpr_eq (p : Program) (e : Expr) : checkExpr (elabProgram p) e = checkExpr p e :=
  checkExprAs_eq p false e false none false

theorem typeArg_eq (p : Program) (e : Expr) : typeArg (elabProgram p) e = typeArg p e :=
  (swapBelow p (5 * sizeOf e + 2)).typeArg e (by omega)

theorem typeArgs_eq (p : Program) (es : List Expr) : typeArgs (elabProgram p) es = typeArgs p es :=
  (swapBelow p (5 * sizeOf es + 3)).typeArgs es (by omega)

theorem ownArgs_eq (p : Program) (es : List Expr) : ownArgs (elabProgram p) es = ownArgs p es :=
  (swapBelow p (5 * sizeOf es + 3)).ownArgs es (by omega)

theorem checkOperands_eq (p : Program) (es : List Expr) :
    checkOperands (elabProgram p) es = checkOperands p es :=
  (swapBelow p (5 * sizeOf es + 3)).checkOperands es (by omega)

theorem checkIndices_eq (p : Program) (q : Place) : checkIndices (elabProgram p) q = checkIndices p q :=
  (swapBelow p (5 * sizeOf q + 4)).checkIndices q (by omega)

theorem typePlace_eq (p : Program) (q : Place) : typePlace (elabProgram p) q = typePlace p q :=
  (swapBelow p (5 * sizeOf q + 1)).typePlace q (by omega)

theorem requireOwnOrigin_eq (p : Program) (q : Place) :
    requireOwnOrigin (elabProgram p) q = requireOwnOrigin p q :=
  (swapBelow p (5 * sizeOf q + 2)).requireOwnOrigin q (by omega)

theorem checkArgs_eq (p : Program) (fit : Fit) (callee : Name) (load : ArgLoad) (prms : List Param)
    (args : List Expr) (k m : Nat) :
    checkArgs (elabProgram p) fit callee load prms args k m = checkArgs p fit callee load prms args k m :=
  (swapBelow p (5 * sizeOf args + 3)).checkArgs fit callee load prms args k m (by omega)

theorem checkArg_eq (p : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) (e : Expr) :
    checkArg (elabProgram p) fit callee prm load e = checkArg p fit callee prm load e :=
  (swapBelow p (5 * sizeOf e + 4)).checkArg fit callee prm load e none (by omega)

end MojoGrimoire.Check.SwapPreservation
