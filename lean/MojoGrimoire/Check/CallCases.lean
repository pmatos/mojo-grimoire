import MojoGrimoire.Check.ArgCases
import MojoGrimoire.Check.Stmt
import MojoGrimoire.Check.Program

/-!
What the checker does with a call and with an expression, one case at a
time: the signature a call finds, the order in which it checks its
arguments, what it does once they are checked, the forms of expression it
checks, and the destructions an expression holds. Proofs reach these
functions through the lemmas here, and only these lemmas unfold them
(ADR-2026-12-04-1042).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

theorem paramState_name (prm : Param) : (paramState prm).name = prm.name := by
  cases h : prm.conv <;> simp [paramState, h]

theorem paramState_ty (prm : Param) : (paramState prm).ty = prm.ty := by
  cases h : prm.conv <;> simp [paramState, h]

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

theorem recheckArgs_eq (prog : Program) (args : List Expr) (ls : List (List Place × Nat)) :
    recheckArgs prog args ls = (do
      recheckLocs prog ls
      recheckLiterals prog args (ls.map (·.2))) := by
  first | (rw [recheckArgs]; done) | (rw [recheckArgs]; rfl) | (unfold recheckArgs; rfl) | (rw [recheckArgs] <;> (intros; contradiction))

/-- Arguments with no cleanup of a getter load nothing more. -/
theorem finishGetterLoads_clean (prog : Program) {es : List Expr} (order : LoadOrder) (t : Ty)
    (clean : gettersHaveCleanup prog es = false) : finishGetterLoads prog es order t = pure t := by
  simp [finishGetterLoads, clean]

/-- Outside the instantiation phase, recording an instantiated body does
nothing. -/
theorem instCall_run (prog : Program) (f : Name) {s : State} (phase : s.phase ≠ .inst) :
    (instCall prog f).run s = .ok ((), s) := by
  have ne : (s.phase == .inst) = false := by
    cases h : s.phase <;> first | rfl | exact absurd h phase
  simp [instCall, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, ne, StateT.run, pure,
    StateT.pure, Except.pure, Except.bind]

/-- A call whose signature has no origin gives its result. -/
theorem refResult_none (prog : Program) (asRef : Bool) {sig : Signature} (args : List Expr)
    (none : sig.origin = none) : refResult prog asRef sig args = pure sig.result := by
  simp [refResult, none]

/-- The standard library's `len` of one argument types it, then checks and
reads it, and gives an `Int` when its type fits; of another number of
arguments it rejects. -/
theorem lenCall_eq (prog : Program) (args : List Expr) (typing : CheckM Unit) (reading : CheckM Ty) :
    lenCall prog args typing reading = (do
      let [e] := args | rejectAfter typing (.noMatchingInit .unknown)
      rejectMisfit ((← operandTy prog e).bind lenMisfit) typing
      if let some err := lenMisfit (← reading) then throw err
      pure .int) := by
  first | (rw [lenCall]; done) | (rw [lenCall]; rfl) | (unfold lenCall; rfl) | (rw [lenCall] <;> (intros; contradiction))

theorem checkExprAs_int (prog : Program) (asRef : Bool) (n : Int) (late : Bool) (target : Option Place) (arg : Bool) :
    checkExprAs prog asRef (.int n) late target arg = pure .int := by
  first | (rw [checkExprAs]; done) | (rw [checkExprAs]; rfl) | (unfold checkExprAs; rfl) | (rw [checkExprAs] <;> (intros; contradiction))

theorem checkExprAs_bool (prog : Program) (asRef : Bool) (b : Bool) (late : Bool) (target : Option Place)
    (arg : Bool) : checkExprAs prog asRef (.bool b) late target arg = pure .bool := by
  first | (rw [checkExprAs]; done) | (rw [checkExprAs]; rfl) | (unfold checkExprAs; rfl) | (rw [checkExprAs] <;> (intros; contradiction))

/-- A place is checked by its indices, then read by reference or copied. -/
theorem checkExprAs_place (prog : Program) (asRef : Bool) (p : Place) (late : Bool) (target : Option Place)
    (arg : Bool) : checkExprAs prog asRef (.place p) late target arg = (do checkIndices prog p; usePlace prog asRef p) := by
  first | (rw [checkExprAs]; done) | (rw [checkExprAs]; rfl) | (unfold checkExprAs; rfl) | (rw [checkExprAs] <;> (intros; contradiction))

/-- Whether a getter is used, and which place a value is assigned to, does
not change the check of a literal, a place or an operator. -/
theorem checkExprAs_unary_modes (prog : Program) (asRef : Bool) (op : UnOp) (a : Expr) (late : Bool)
    (target : Option Place) (arg : Bool) :
    checkExprAs prog asRef (.unary op a) late target arg = checkExprAs prog asRef (.unary op a) := by
  rw [checkExprAs, checkExprAs]

theorem checkExprAs_binary_modes (prog : Program) (asRef : Bool) (op : BinOp) (a b : Expr) (late : Bool)
    (target : Option Place) (arg : Bool) :
    checkExprAs prog asRef (.binary op a b) late target arg = checkExprAs prog asRef (.binary op a b) := by
  rw [checkExprAs.eq_def, checkExprAs.eq_def]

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
        | "len", [e], .unknownFunction _ => lenCall prog args (typeArgs prog args) (match e with
          | .place p => do checkIndices prog p; readPlace prog p
          | e@(.list t es) =>
            if emptyFirst e then rejectAfter (typeArgs prog es) (.noMatchingInit .unknown)
            else if t matches .array .. then lenLiteral prog es
            else checkExprAs prog false e
          | e => do checkExprAs prog (← locOf prog e).isSome e)
        | "len", _, .unknownFunction _ => lenCall prog args (typeArgs prog args) (pure .unknown)
        | "print", ps, .unknownFunction _ => do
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

/-- A value that no call or method builds in place, and no `List(...)`,
changes nothing that the assigned place could alias. -/
theorem checkConstructed_value (prog : Program) (p : Place) {e : Expr} (notCall : ∀ f args, e ≠ .call f args)
    (notMethod : ∀ q m args, e ≠ .method q m args) (notInit : ∀ u args, e ≠ .listInit u args) :
    checkConstructed prog p e = pure () := by
  cases e <;> first
    | exact absurd rfl (notCall _ _) | exact absurd rfl (notMethod _ _ _) | exact absurd rfl (notInit _ _)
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

theorem placeDrops_var (x : Name) : placeDrops (.var x) = [] := by first | (rw [placeDrops]; done) | (rw [placeDrops]; rfl) | (unfold placeDrops; rfl) | (rw [placeDrops] <;> (intros; contradiction))
theorem placeDrops_field (q : Place) (f : Name) : placeDrops (.field q f) = placeDrops q := by first | (rw [placeDrops]; done) | (rw [placeDrops]; rfl) | (unfold placeDrops; rfl) | (rw [placeDrops] <;> (intros; contradiction))

theorem placeDrops_index (q : Place) (i : Expr) : placeDrops (.index q i) = placeDrops q ++ exprDrops i := by
  rw [placeDrops]

theorem exprDrops_int (n : Int) : exprDrops (.int n) = [] := by first | (rw [exprDrops]; done) | (rw [exprDrops]; rfl) | (unfold exprDrops; rfl) | (rw [exprDrops] <;> (intros; contradiction))
theorem exprDrops_bool (b : Bool) : exprDrops (.bool b) = [] := by first | (rw [exprDrops]; done) | (rw [exprDrops]; rfl) | (unfold exprDrops; rfl) | (rw [exprDrops] <;> (intros; contradiction))
theorem exprDrops_place (p : Place) : exprDrops (.place p) = placeDrops p := by first | (rw [exprDrops]; done) | (rw [exprDrops]; rfl) | (unfold exprDrops; rfl) | (rw [exprDrops] <;> (intros; contradiction))
theorem exprDrops_call (f : Name) (args : List Expr) : exprDrops (.call f args) = exprsDrops args := by
  first | (rw [exprDrops]; done) | (rw [exprDrops]; rfl) | (unfold exprDrops; rfl) | (rw [exprDrops] <;> (intros; contradiction))
theorem exprDrops_unary (op : UnOp) (a : Expr) : exprDrops (.unary op a) = exprDrops a := by first | (rw [exprDrops]; done) | (rw [exprDrops]; rfl) | (unfold exprDrops; rfl) | (rw [exprDrops] <;> (intros; contradiction))
theorem exprDrops_binary (op : BinOp) (a b : Expr) : exprDrops (.binary op a b) = exprDrops a ++ exprDrops b := by
  first | (rw [exprDrops]; done) | (rw [exprDrops]; rfl) | (unfold exprDrops; rfl) | (rw [exprDrops] <;> (intros; contradiction))
theorem exprsDrops_nil : exprsDrops [] = [] := by first | (rw [exprsDrops]; done) | (rw [exprsDrops]; rfl) | (unfold exprsDrops; rfl) | (rw [exprsDrops] <;> (intros; contradiction))
theorem exprsDrops_cons (e : Expr) (es : List Expr) : exprsDrops (e :: es) = exprDrops e ++ exprsDrops es := by
  first | (rw [exprsDrops]; done) | (rw [exprsDrops]; rfl) | (unfold exprsDrops; rfl) | (rw [exprsDrops] <;> (intros; contradiction))

/-- A call has cleanup until its getter is called only when it reads a
getter late; a literal, a place and an operator have none. -/
theorem getterHasCleanup_call (prog : Program) (f : Name) (args : List Expr) :
    getterHasCleanup prog (.call f args) = (lateGetter prog f && gettersHaveCleanup prog args) := by
  first | (rw [getterHasCleanup]; done) | (rw [getterHasCleanup]; rfl) | (unfold getterHasCleanup; rfl) | (rw [getterHasCleanup] <;> (intros; contradiction))
theorem getterHasCleanup_int (prog : Program) (n : Int) : getterHasCleanup prog (.int n) = false := by
  first | (rw [getterHasCleanup]; done) | (rw [getterHasCleanup]; rfl) | (unfold getterHasCleanup; rfl) | (rw [getterHasCleanup] <;> (intros; contradiction))
theorem getterHasCleanup_bool (prog : Program) (b : Bool) : getterHasCleanup prog (.bool b) = false := by
  first | (rw [getterHasCleanup]; done) | (rw [getterHasCleanup]; rfl) | (unfold getterHasCleanup; rfl) | (rw [getterHasCleanup] <;> (intros; contradiction))
theorem getterHasCleanup_place (prog : Program) (p : Place) : getterHasCleanup prog (.place p) = false := by
  first | (rw [getterHasCleanup]; done) | (rw [getterHasCleanup]; rfl) | (unfold getterHasCleanup; rfl) | (rw [getterHasCleanup] <;> (intros; contradiction))
theorem getterHasCleanup_unary (prog : Program) (op : UnOp) (a : Expr) :
    getterHasCleanup prog (.unary op a) = false := by
  first | (rw [getterHasCleanup]; done) | (rw [getterHasCleanup]; rfl) | (unfold getterHasCleanup; rfl) | (rw [getterHasCleanup] <;> (intros; contradiction))
theorem getterHasCleanup_binary (prog : Program) (op : BinOp) (a b : Expr) :
    getterHasCleanup prog (.binary op a b) = false := by
  first | (rw [getterHasCleanup]; done) | (rw [getterHasCleanup]; rfl) | (unfold getterHasCleanup; rfl) | (rw [getterHasCleanup] <;> (intros; contradiction))
theorem gettersHaveCleanup_nil (prog : Program) : gettersHaveCleanup prog [] = false := by
  first | (rw [gettersHaveCleanup]; done) | (rw [gettersHaveCleanup]; rfl) | (unfold gettersHaveCleanup; rfl) | (rw [gettersHaveCleanup] <;> (intros; contradiction))
theorem gettersHaveCleanup_cons (prog : Program) (e : Expr) (es : List Expr) :
    gettersHaveCleanup prog (e :: es) = (getterHasCleanup prog e || gettersHaveCleanup prog es) := by
  first | (rw [gettersHaveCleanup]; done) | (rw [gettersHaveCleanup]; rfl) | (unfold gettersHaveCleanup; rfl) | (rw [gettersHaveCleanup] <;> (intros; contradiction))

/-- Whether an `and` or an `or` may give a type that lacks `__bool__`:
both operands may, the one that is no nested test asked first. Any other
binary operation, or any other expression but one with drops, may when
its form gives such a type. -/
theorem lackingTy_candidate_binary (prog : Program) (formTy : Expr → CheckM (Option Ty)) (op : BinOp)
    (a b : Expr) :
    lackingTy.candidate prog formTy (.binary op a b) = (do
      unless op == .and || op == .or do
        return (lackingTy.lacking prog (← formTy (.binary op a b))).isSome
      if nestedTest b then
        unless ← lackingTy.candidate prog formTy a do return false
        lackingTy.candidate prog formTy b
      else
        unless ← lackingTy.candidate prog formTy b do return false
        lackingTy.candidate prog formTy a) := by
  rw [lackingTy.candidate]

theorem lackingTy_candidate_other (prog : Program) (formTy : Expr → CheckM (Option Ty)) (e : Expr)
    (notBinary : ∀ op a b, e ≠ .binary op a b) (notDrops : ∀ x pre early post, e ≠ .withDrops x pre early post) :
    lackingTy.candidate prog formTy e = (do pure (lackingTy.lacking prog (← formTy e)).isSome) := by
  cases e <;> first
    | exact absurd rfl (notBinary _ _ _) | exact absurd rfl (notDrops _ _ _ _)
    | (rw [lackingTy.candidate.eq_def]; done) | (rw [lackingTy.candidate.eq_def]; rfl)

end MojoGrimoire.Check
