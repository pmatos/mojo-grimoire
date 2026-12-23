import MojoGrimoireProofs.Check.ArgCases
import MojoGrimoireProofs.Check.CallCleanupCases
import MojoGrimoire.Check.Stmt
import MojoGrimoire.Check.Program

/-!
What the checker does with a call and with an expression, one case at a
time: the signature a call finds, the order in which it checks its
arguments, what it does once they are checked, the forms of expression it
checks. Proofs reach these functions through the lemmas here, and only
these lemmas unfold them
(ADR-2026-12-04-1042).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

theorem paramState_read {prm : Param} (h : prm.conv = .read) : (paramState prm).access = .readOnly := by
  simp [paramState, h]

/-- The type of an operand found from its form: a literal's, a place's,
the result of a call's signature unless a variable hides its callee, and
an operator's result. -/
theorem formTy_int (prog : Program) (n : Int) : operandTy.formTy prog (.int n) = pure (some .int) := by
  first | (rw [operandTy.formTy]; done) | (rw [operandTy.formTy]; rfl) | (unfold operandTy.formTy; rfl)
theorem formTy_bool (prog : Program) (b : Bool) : operandTy.formTy prog (.bool b) = pure (some .bool) := by
  first | (rw [operandTy.formTy]; done) | (rw [operandTy.formTy]; rfl) | (unfold operandTy.formTy; rfl)
theorem formTy_place (prog : Program) (p : Place) :
    operandTy.formTy prog (.place p) = (do pure (some (← placeTy prog p))):= by
  first | (rw [operandTy.formTy]; done) | (rw [operandTy.formTy]; rfl) | (unfold operandTy.formTy; rfl)
theorem formTy_call (prog : Program) (f : Name) (args : List Expr) :
    operandTy.formTy prog (.call f args) = (do
      if (← findVar f).isSome then pure none
      else pure (match callSig prog f with
        | .ok sig => some sig.result
        | .error _ => if f == "len" then some .int else none)) := by
  first | (rw [operandTy.formTy]; done) | (rw [operandTy.formTy]; rfl) | (unfold operandTy.formTy; rfl)
theorem formTy_invert (prog : Program) (a : Expr) :
    operandTy.formTy prog (.unary .invert a) = pure (testResultTy prog a) := by
  first | (rw [operandTy.formTy]; done) | (rw [operandTy.formTy]; rfl) | (unfold operandTy.formTy; rfl)
theorem formTy_unary (prog : Program) (op : UnOp) (a : Expr) (h : op ≠ .invert) :
    operandTy.formTy prog (.unary op a) = pure (some (if op == .neg then .int else .bool)) := by
  cases op <;> first | contradiction | (first | (rw [operandTy.formTy]; rfl) | (unfold operandTy.formTy; rfl))
theorem formTy_binary (prog : Program) (op : BinOp) (a b : Expr) :
    operandTy.formTy prog (.binary op a b) = (do
      if op == .and || op == .or then
        let tb ← operandTy.formTy prog b
        if !(tb.any testedSame) then return some .bool
        pure (if (← operandTy.formTy prog a) == tb then tb else some .bool)
      else pure (some (binaryResult op))) := by
  first | (rw [operandTy.formTy]; done) | (rw [operandTy.formTy]; rfl) | (unfold operandTy.formTy; rfl)

section
variable (prog : Program) (fit : Fit) (callee : Name) (load : ArgLoad) (n m : Nat)

theorem checkArgs_cons (p : Param) (ps : List Param) (a : Expr) (args : List Expr) :
    checkArgs prog fit callee load (p :: ps) (a :: args) n m = (do
      let l ← checkArg prog fit callee p load (argChecked load a)
        (argRest load (misfitRest (ownArgs prog args) (checkArgs prog fit callee load ps args n m)))
      pure (l :: (← checkArgs prog fit callee load ps args n m))) := by
  rw [checkArgs]

end

/-- A call checks its arity once its arguments' own expressions are typed,
then its arguments, then the exclusivity of the locations it passes. -/
theorem callOrder_eq {α : Type} (typing : CheckM Unit) (arity : Option CheckError) (locs : List PassedLoc)
    (check : CheckM α) :
    callOrder typing arity locs check = (do
      rejectMisfit arity typing
      let r ← check
      checkExclusive locs
      pure r) := by
  first | (rw [callOrder]; done) | (rw [callOrder]; rfl) | (unfold callOrder; rfl) | (rw [callOrder] <;> (intros; contradiction))

/-- Once its arguments are checked, a call reads them again, loads its
getters' arguments, records the places it changes, records the body it
instantiates, and gives its result. -/
theorem finishCall_eq (prog : Program) (asRef late : Bool) (callee : Name) (sig : Signature) (args : List Expr)
    (marks : List (List Place × Nat)) :
    finishCall prog asRef late callee sig args marks = (do
      recheckArgs prog args marks
      unless late && lateGetter prog callee do
        let _ ← finishGetterLoads prog args (callLoadOrder prog callee sig.params) .noneType
      args.forM (checkArgLiteralDrops prog)
      for q in consumedArgs sig.params args do markMoved prog q
      for q in ← changedArgs prog sig.params args do changePlace prog q
      recheckIntElemArgs prog sig.params args marks
      instCall prog callee
      refResult prog asRef sig args) := by
  unfold finishCall
  rfl

/-- Nor does it change the check of a call that reads no getter late. -/
theorem checkExprAs_call_modes (prog : Program) (asRef : Bool) {f : Name} (args : List Expr) (late : Bool)
    (target : Option Place) (arg : Bool) (h : lateGetter prog f = false) :
    checkExprAs prog asRef (.call f args) late target arg = checkExprAs prog asRef (.call f args) := by
  rw [checkExprAs.eq_def, checkExprAs.eq_def]
  simp only [finishCall_eq, h, Bool.and_false]

/-- A call resolves its callee (`resolveCallee`), types its arguments
before its first, a place, requires the receiver of an in-place method mutable, rejects a variable that hides its
callee, then checks its arguments against its signature and finishes; with
no signature, a call of `len` that no function declares is the standard
library's `len`. -/
theorem checkExprAs_call (prog : Program) (asRef : Bool) (f : Name) (args : List Expr) (late : Bool)
    (target : Option Place) (arg : Bool) :
    checkExprAs prog asRef (.call f args) late target arg = (do
      if let .place p :: rest := args then
        resolveCallee prog f (typePlace prog p)
        typeFirst prog f (typePlace prog p) (rest.attach.map fun ⟨a, _⟩ => (a, typeArg prog a))
      else resolveCallee prog f
      requireInPlace f args
      rejectCalledVar prog f (typeArgs prog args)
      match callSig prog f with
      | .ok sig =>
        let fit := if (findStruct prog f).isSome then Fit.init (.struct f) else .call
        let locs ← locationArgs prog sig.params args
        let ks ← callOrder (ownArgs prog args)
          (lateResolution prog (← get).resolved f <|> arityMisfit fit f sig.params.length args.length) locs
          (checkArgs prog fit f .call sig.params args sig.params.length args.length)
        finishCall prog asRef late f sig args ks
      | .error err =>
        match f, args, err with
        | "len", [e], .unknownVariable _ => lenCall prog args (typeArgs prog args) (match e with
          | .place p => do checkIndices prog p; readPlace prog p
          | e@(.list t es) =>
            if emptyFirst e then rejectAfter (typeArgs prog es) (.noMatchingInit .unknown)
            else if t matches .array .. then lenLiteral prog es
            else checkExprAs prog false e
          | e => do checkExprAs prog (← locOf prog e).isSome e)
        | "len", _, .unknownVariable _ => lenCall prog args (typeArgs prog args) (pure .unknown)
        | "print", ps, .unknownVariable _ => do
          let ks ← typedFirst (typeArgs prog ps) (printArgs prog ps)
          recheckPlaces prog ps ks
          recheckLiterals prog ps ks
          let _ ← finishGetterLoads prog ps .getters .noneType
          ps.forM (checkPrintLiteralDrops prog)
          pure .noneType
        | _, _, .missingMethod .. | _, _, .noMatchingInit .. | _, _, .ambiguousCall .. =>
          rejectAfter (typeArgs prog args) err
        | _, _, _ => throw err) := by
  rw [checkExprAs.eq_def]; rfl

/-- `print` reads a place by reference, as it is. -/
theorem checkPrintArg_place (prog : Program) (p : Place) :
    checkPrintArg prog (.place p) = (do
      checkIndices prog p
      let t ← readPlace prog p
      unless printable t do throw (CheckError.notPrintable t)) := by
  first | (rw [checkPrintArg]; done) | (rw [checkPrintArg]; rfl) | (unfold checkPrintArg; rfl) | (rw [checkPrintArg] <;> (intros; contradiction))

/-- `print` checks any other value but a string by reference. -/
theorem checkPrintArg_value (prog : Program) {e : Expr} (notPlace : ∀ p, e ≠ .place p) (notStr : ∀ t, e ≠ .str t)
    (notDrops : ∀ inner pre early post, e ≠ .withDrops inner pre early post) :
    checkPrintArg prog e = (do
      let t ← checkExprAs prog true e true
      unless printable t do throw (CheckError.notPrintable t)) := by
  cases e
  case place p => exact absurd rfl (notPlace p)
  case str t => exact absurd rfl (notStr t)
  case withDrops inner pre early post => exact absurd rfl (notDrops inner pre early post)
  all_goals (rw [checkPrintArg] <;> first | rfl | (intros; cases ‹_ = _›))

theorem printable_int : printable .int = true := rfl
theorem printable_bool : printable .bool = true := rfl
theorem printable_none : printable .noneType = false := rfl

/-- Apart from calls, methods, list initialization and direct transfers,
no result is built in place with an argument it could alias. -/
theorem checkConstructed_value (prog : Program) (p : Place) {e : Expr} (notCall : ∀ f args, e ≠ .call f args)
    (notMethod : ∀ q m args, e ≠ .method q m args) (notInit : ∀ u args, e ≠ .listInit u args)
    (notMove : ∀ q, e ≠ .transfer q) : checkConstructed prog p e = pure () := by
  cases e <;> first
    | exact absurd rfl (notCall _ _) | exact absurd rfl (notMethod _ _ _) | exact absurd rfl (notInit _ _)
    | exact absurd rfl (notMove _)
    | rfl

/-- A call that builds no value in place, as one whose signature is not
found or whose result is passed by value, changes nothing that the
assigned place could alias. -/
theorem checkConstructed_call (prog : Program) (p : Place) (f : Name) (args : List Expr)
    (byValue : ∀ sig, callSig prog f = .ok sig →
      (sig.origin.isNone && (sig.generic || !byValueIn prog sig.result)) = false) :
    checkConstructed prog p (.call f args) = pure () := by
  simp only [checkConstructed]
  cases h : callSig prog f with
  | error => funext s; rfl
  | ok sig =>
    simp only [byValue sig h, Bool.false_eq_true, ite_false]
    funext s; rfl

end MojoGrimoire.Check
