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

theorem paramState_name (prm : Param) : (paramState prm).name = prm.name := by
  cases h : prm.conv <;> simp [paramState, h]

theorem paramState_ty (prm : Param) : (paramState prm).ty = prm.ty := by
  cases h : prm.conv <;> simp [paramState, h]

theorem paramState_read {prm : Param} (h : prm.conv = .read) (whole : ∀ u k, prm.ty ≠ .listIter u k) :
    (paramState prm).access = .readOnly := by
  obtain ⟨c, x, t⟩ := prm
  cases h
  cases t <;> first | rfl | exact absurd rfl (whole _ _)

/-- A parameter that is no view keeps the access of its convention. -/
theorem paramState_held {p : Param} (plain : ∀ u k, p.ty ≠ .listIter u (.view k)) (a : Access) :
    paramState.held p a = a := by
  unfold paramState.held
  split
  · next eq => exact absurd eq (plain _ _)
  · rfl

/-- A mutable parameter starts with mutable access. -/
theorem paramState_mutable {p : Param} (mutableParam : p.conv = .mutable)
    (plain : ∀ u k, p.ty ≠ .listIter u (.view k)) : (paramState p).access = .mutable := by
  simp [paramState, mutableParam, paramState_held plain]

/-- The type of an operand found from its form: a literal's, a place's,
the result of a call's signature unless a variable hides its callee, and
an operator's result. -/
theorem formTy_int (prog : Program) (arg : Bool) (n : Int) :
    operandTy.formTy prog arg (.int n) = pure (some .int) := by rw [operandTy.formTy]
theorem formTy_bool (prog : Program) (arg : Bool) (b : Bool) :
    operandTy.formTy prog arg (.bool b) = pure (some .bool) := by rw [operandTy.formTy]
theorem formTy_place (prog : Program) (arg : Bool) (p : Place) :
    operandTy.formTy prog arg (.place p) = (do pure (some (← placeTy prog p))) := by
  rw [operandTy.formTy]
theorem formTy_unary (prog : Program) (arg : Bool) (op : UnOp) (a : Expr) :
    operandTy.formTy prog arg (.unary op a) = (match op with
      | .invert => do pure ((← operandTy.formTy prog arg a).bind fun t => (invertTy prog t).toOption)
      | .neg | .pos => do pure (some (((← operandTy.formTy prog arg a).filter (· matches .num _)).getD .int))
      | .cast t => pure (some (.num t))
      | .not | .truth => pure (some .bool)) := by
  cases op <;> first | (rw [operandTy.formTy]; done) | (rw [operandTy.formTy]; rfl) | (rw [operandTy.formTy] <;> (intros; contradiction))
theorem formTy_binary (prog : Program) (arg : Bool) (op : BinOp) (a b : Expr) :
    operandTy.formTy prog arg (.binary op a b) = (do
      if op == .and || op == .or then
        let tb ← operandTy.formTy prog arg b
        if !((tb.map textual).any testedSame) then return some .bool
        pure (decidingTy (← operandTy.formTy prog arg a) tb <|> some .bool)
      else if computes op then pure (some (binaryResult op (← operandTy.formTy prog arg a)))
      else pure (some .bool)) := by
  rw [operandTy.formTy]

section
variable (prog : Program) (fit : Fit) (callee : Name) (load : ArgLoad) (n m : Nat)

theorem checkArgs_nil :
    checkArgs prog fit callee load [] [] n m = pure [] := by rw [checkArgs]

theorem checkArgs_short (p : Param) (ps : List Param) :
    checkArgs prog fit callee load (p :: ps) [] n m = throw (fit.misfit (.arityMismatch callee n m)) := by
  rw [checkArgs] <;> (intros; simp_all)

theorem checkArgs_long (a : Expr) (args : List Expr) :
    checkArgs prog fit callee load [] (a :: args) n m = throw (fit.misfit (.arityMismatch callee n m)) := by
  rw [checkArgs] <;> (intros; simp_all)

theorem checkArgs_cons (p : Param) (ps : List Param) (a : Expr) (args : List Expr)
    (notSetter : setterCallee callee = false) (kept : load ≠ .assigned) :
    checkArgs prog fit callee load (p :: ps) (a :: args) n m = (do
      let l ← elementArg load (ownArgs prog args) <| checkArg prog fit callee p load (argChecked load a)
        (argRest load (misfitRest (ownArgs prog args) (checkArgs prog fit callee load ps args n m)))
      pure (l :: (← checkArgs prog fit callee load ps args n m))) := by
  have obtained : argLoadOf load callee args a = load := by simp [argLoadOf, notSetter]
  have reads (l : List Place × Nat) : argLocs prog load a l = pure l := by
    cases load <;> first | rfl | exact absurd rfl kept
  rw [checkArgs]
  simp only [obtained, reads, pure_bind]

end

/-- A call checks its arity once its arguments' own expressions are typed,
then its arguments, then the exclusivity of the locations it passes, as the
operands of an operation that `finish` completes. -/
theorem callOrder_eq {α β : Type} (typing : CheckM Unit) (arity : Option CheckError) (locs : List PassedLoc)
    (check : CheckM α) (finish : α → CheckM β) :
    callOrder typing arity locs check finish = operation (do
      rejectMisfit arity typing
      let r ← check
      checkExclusive locs
      pure r) finish := rfl

/-- A call of an ordinary callee waits for no operation. -/
theorem waits_ordinary (prog : Program) (late : Bool) {callee : Name} (ordinary : OrdinaryCallee callee) :
    waits prog late callee = pure false := by
  simp only [waits, ordinary.notLate prog, Bool.and_false, Bool.false_and]
  rfl

/-- So the places that its arguments take move at once. -/
theorem takePlaces_ordinary (prog : Program) (late : Bool) {callee : Name} (ordinary : OrdinaryCallee callee)
    (ps : List Place) : takePlaces prog late callee ps = (do
      for q in ps do markMoved prog q
      pure []) := by
  simp only [takePlaces, waits_ordinary prog late ordinary, pure_bind, Bool.and_false, Bool.false_eq_true, ite_false]

/-- Once its arguments are checked, a call of an ordinary callee that does
not raise reads them again, loads its getters' arguments, takes what they
transfer, rejects a getter that raises where nothing may, checks the steps of its getters, records the places it changes, those that
the pointers in its arguments lead to among them,
and the body it instantiates, and gives its result. -/
theorem finishCall_eq (prog : Program) (asRef late : Bool) {callee : Name} (sig : Signature) (args : List Expr)
    (marks : List (List Place × Nat)) (ordinary : OrdinaryCallee callee) :
    finishCall prog asRef late callee sig args marks = (do
      checkCallee prog (match calleeStruct prog callee with
        | some sd => sd.init
        | none => findCallee prog callee)
      let loaded ← loadedArgs prog callee sig.params args
      let order := callLoadOrder prog callee sig.params
      prepareArgs prog sig.params args
      recheckArgs prog loaded marks
      let _ ← finishGetterLoads prog loaded order .noneType
      args.forM (checkArgLiteralDrops prog)
      for q in takenArgs sig.params args do markMoved prog q
      leaveEdge
      let own ← changedArgs prog sig.params args
      let reached ← reachedByCall prog callee sig.params args
      rejectOwed
      settleSteps prog order loaded
      claimSlots prog
      for q in own ++ reached do changePlace prog q
      recheckIntElemArgs prog sig.params args marks
      backDrops prog sig.params args
      instCall prog callee
      refResult prog asRef sig args) := by
  have pending : pendingArgs callee args = args := by simp [pendingArgs, ordinary.notSetter]
  unfold finishCall finishCallWith recordCall
  simp only [pending, ordinary.notLate prog, waits_ordinary prog late ordinary, takePlaces_ordinary prog late ordinary,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, bind_assoc, pure_bind]
  rfl

/-- The arguments of an ordinary callee are read as they are. -/
theorem loadedArgs_ordinary (prog : Program) {callee : Name} (ordinary : OrdinaryCallee callee) (ps : List Param)
    (args : List Expr) : loadedArgs prog callee ps args = pure args := by
  cases ps <;> cases args <;>
    simp [loadedArgs, ordinary.notLate prog, ordinary.notSetter]

/-- A call that does not raise needs no handler. -/
theorem checkRaises_false : checkRaises false = pure () := rfl

theorem recheckArgs_eq (prog : Program) (args : List Expr) (ls : List (List Place × Nat)) :
    recheckArgs prog args ls = (do
      recheckLocs prog ls
      recheckLiterals prog args (ls.map (·.2))) := by
  first | (rw [recheckArgs]; done) | (rw [recheckArgs]; rfl) | (unfold recheckArgs; rfl) | (rw [recheckArgs] <;> (intros; contradiction))

/-- Arguments with no cleanup of a getter load nothing more. -/
theorem finishGetterLoads_clean (prog : Program) {es : List Expr} (order : LoadOrder) (t : Ty)
    (clean : gettersHaveCleanup prog es = false) : finishGetterLoads prog es order t = pure t := by
  simp [finishGetterLoads, clean]

/-- Outside the instantiation phase, recording an instantiated body changes
nothing. It fails on an `@unavailable` one. -/
theorem instCall_run (prog : Program) (f : Name) {s out : State} {u : Unit} (phase : s.phase ≠ .inst)
    (ok : (instCall prog f).run s = .ok (u, out)) : out = s := by
  have ne : (s.phase == .inst) = false := by
    cases h : s.phase <;> first | rfl | exact absurd h phase
  have last : (do
      unless (← get).phase == .inst do return
      if let some b := calleeBody prog f then instRecord (.call b) else (libraryCalls f).forM instRecord : CheckM Unit).run s =
        .ok ((), s) := by
    simp [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, ne, StateT.run, pure,
      StateT.pure, Except.pure, Except.bind]
  unfold instCall at ok
  rw [StateT.run_bind] at ok
  change (if (s.phase == .type && !prog.decorators.isEmpty) = true then _ else _ : CheckM Unit).run s = _ at ok
  split at ok
  · split at ok
    · rename_i body
      split at ok
      · cases ok
      · rw [body] at last
        exact (congrArg Prod.snd (Except.ok.inj (last.symm.trans ok))).symm
    · exact (congrArg Prod.snd (Except.ok.inj (last.symm.trans ok))).symm
  · exact (congrArg Prod.snd (Except.ok.inj (last.symm.trans ok))).symm

/-- A call whose signature has no origin gives its result. -/
theorem refResult_none (prog : Program) (asRef : Bool) {sig : Signature} (args : List Expr)
    (none : sig.origin = none) : refResult prog asRef sig args = pure sig.result := by
  simp [refResult, none, Signature.ownedOrigin_none none]

/-- The standard library's `len` of one argument types it, then checks and
reads it, and gives an `Int` when its type fits; of another number of
arguments it rejects. -/
theorem lenCall_eq (prog : Program) (args : List Expr) (typing : CheckM Unit) (reading : CheckM Ty) :
    lenCall prog args typing reading = (do
      let [e] := args | rejectAfter typing (.noMatchingInit .unknown)
      rejectMisfit ((← operandTy prog e).bind lenMisfit) typing
      let t ← reading
      if let some err := lenMisfit t then throw err
      deadValue prog e
      reachThrough prog t e
      pure .int) := by
  first | (rw [lenCall]; done) | (rw [lenCall]; rfl) | (unfold lenCall; rfl) | (rw [lenCall] <;> (intros; contradiction))

theorem checkExprAs_int (prog : Program) (asRef : Bool) (n : Int) (late : Bool) (target : Option Place) (arg : Bool) :
    checkExprAs prog asRef (.int n) late target arg = pure .int := by
  first | (rw [checkExprAs]; done) | (rw [checkExprAs]; rfl) | (unfold checkExprAs; rfl) | (rw [checkExprAs] <;> (intros; contradiction))

theorem checkExprAs_bool (prog : Program) (asRef : Bool) (b : Bool) (late : Bool) (target : Option Place)
    (arg : Bool) : checkExprAs prog asRef (.bool b) late target arg = pure .bool := by
  first | (rw [checkExprAs]; done) | (rw [checkExprAs]; rfl) | (unfold checkExprAs; rfl) | (rw [checkExprAs] <;> (intros; contradiction))

/-- A place is checked by its indices, then read by reference or copied. A copy that is a call
may change what the pointers in the value lead to. -/
theorem checkExprAs_place (prog : Program) (asRef : Bool) (p : Place) (late : Bool) (target : Option Place)
    (arg : Bool) : checkExprAs prog asRef (.place p) late target arg = (do
      checkIndices prog p
      reachWhen prog (.place p) (← usePlace prog asRef p) (!asRef && copyCalls prog ·)) := by
  first | (rw [checkExprAs]; done) | (rw [checkExprAs]; rfl) | (unfold checkExprAs; rfl) | (rw [checkExprAs] <;> (intros; contradiction))

/-- A place read by reference is not copied, so its check is that of its indices and the read. -/
theorem checkExprAs_placeRef (prog : Program) (p : Place) (late : Bool) (target : Option Place) (arg : Bool) :
    checkExprAs prog true (.place p) late target arg = (do checkIndices prog p; readPlace prog p) := by
  rw [checkExprAs_place, usePlace_true]
  exact congrArg _ (funext fun _ => bind_pure _)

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

/-- `print` reads a place by reference, as it is. -/
theorem checkPrintArg_place (prog : Program) (p : Place) :
    checkPrintArg prog (.place p) = (do
      checkIndices prog p
      let t ← readPlace prog p
      unless printable prog t do throw (CheckError.notPrintable t)
      checkWriters prog t) := by
  rw [checkPrintArg] <;> first | (simp [printedNames?, unresolvedPrint, unsettled]; done) | (intros; contradiction)

/-- `print` checks any other value but a string, a literal or a function by reference. -/
theorem checkPrintArg_value (prog : Program) {e : Expr} (notPlace : ∀ p, e ≠ .place p) (notStr : ∀ t, e ≠ .str t)
    (notDrops : ∀ inner pre early post, e ≠ .withDrops inner pre early post) (notList : ∀ t es, e ≠ .list t es)
    (notFun : ∀ f, e ≠ .funRef f) :
    checkPrintArg prog e = (do
      let t ← checkExprAs prog true e true
      unless printable prog t do throw (CheckError.notPrintable t)
      checkWriters prog t) := by
  cases e <;> first
    | exact absurd rfl (notPlace _) | exact absurd rfl (notStr _) | exact absurd rfl (notDrops _ _ _ _)
    | exact absurd rfl (notList _ _) | exact absurd rfl (notFun _)
    | (rw [checkPrintArg] <;> first | (simp [printedNames?, unresolvedPrint, unsettled]; done) | (intros; contradiction))

theorem printable_int (prog : Program) : printable prog .int = true := by simp [printable]
theorem printable_bool (prog : Program) : printable prog .bool = true := by simp [printable]
theorem printable_none (prog : Program) : printable prog .noneType = false := by simp [printable]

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
