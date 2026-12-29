import MojoGrimoireProofs.Check.CallCases

/-!
What the checker does with a call of an ordinary callee, a name that is no
internal operation of the model (`OrdinaryCallee`): it resolves the callee,
checks the arguments against its signature and finishes, or reports that
the program declares none. Proofs reach the check of a call through the
lemmas here (ADR-2026-12-04-1042).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Finishing a call of an ordinary callee does not depend on whether its
value is read late. -/
theorem finishCall_late (prog : Program) (asRef late : Bool) {f : Name} (sig : Signature) (args : List Expr)
    (ordinary : OrdinaryCallee f) :
    finishCall prog asRef late f sig args = finishCall prog asRef false f sig args := by
  funext marks
  rw [finishCall_eq prog asRef late sig args marks ordinary, finishCall_eq prog asRef false sig args marks ordinary]

/-- Nor does it change the check of a call of an ordinary callee. -/
theorem checkExprAs_call_modes (prog : Program) (asRef : Bool) {f : Name} (args : List Expr) (late : Bool)
    (target : Option Place) (arg : Bool) (h : OrdinaryCallee f) :
    checkExprAs prog asRef (.call f args) late target arg = checkExprAs prog asRef (.call f args) := by
  rw [checkExprAs.eq_def, checkExprAs.eq_def]
  simp only [fun sig => finishCall_late prog asRef late sig args h]

/-- What a call reports about a callee that has no signature: `len` and
`print` are the standard library's, and any other ordinary callee is
rejected. -/
def missingCall (prog : Program) (f : Name) (args : List Expr) (err : CheckError) : CheckM Ty :=
  match f, args, err with
  | "len", [e], .unknownVariable _ =>
    lenCall prog args (typeArgs prog args) (operation (match e with
      | .place p => do checkIndices prog p; readPlace prog p
      | e@(.list t es) =>
        if emptyFirst e then rejectAfter (typeArgs prog es) (.noMatchingInit .unknown)
        else if t matches .array .. then plainly (lenLiteral prog false es)
        else checkExprAs prog false e
      | e => do checkExprAs prog (← locOf prog e).isSome e)
      fun t => do settleOperands prog .getters args; pure t)
  | "len", _, .unknownVariable _ => lenCall prog args (typeArgs prog args) (pure .unknown)
  | "print", ps, .unknownVariable _ => checkWriting prog f ps (ownArgs prog ps) (printArgs prog ps)
  | _, _, .arityMismatch .. | _, _, .unexpectedKeyword .. | _, _, .missingMethod ..
  | _, _, .noMatchingInit .. | _, _, .ambiguousCall .. | _, _, .badUnpack
  | _, _, .invalidType .. => rejectAfter (typeArgs prog args) err
  | g, _, .unknownVariable _ =>
    if lacksBrackets prog g args.length then rejectAfter (typeArgs prog args) (.noMatchingInit .unknown) else throw err
  | _, _, _ => throw err

/-- The arguments and the result of a call of an ordinary callee: the
locations of its arguments, their number and their own checks, then what
finishes the call. -/
theorem checkInvocation_ordinary (prog : Program) {f : Name} (sig : Signature) (n : Nat)
    (typing : CheckM Unit) (locations : CheckM (List PassedLoc)) (check : Fit → CheckM (List (List Place × Nat)))
    (finish : List (List Place × Nat) → CheckM Ty) (ordinary : OrdinaryCallee f) :
    checkInvocation prog f sig n typing locations check finish = (do
      let fit := if (findStruct prog f).isSome then Fit.init (.struct f) else boundFit prog f sig.params .call
      let locs ← locations
      callOrder typing (arityMisfit fit f sig.params.length n) (callLocations f sig.params locs) (check fit) finish) := by
  have name : calleeName f = f := by simp [calleeName, ordinary.unturned]
  unfold checkInvocation
  simp only [ordinary.string, ordinary.struct prog, name, textFit, calleeFit, ordinary.noMethod, ordinary.unturned, lateResolution, ordinary.early, ordinary.address,
    Bool.false_and, Bool.false_eq_true, ite_false, ite_true, List.isEmpty_nil,
    Bool.not_true, ordinary.noFault, ordinary.pick, Option.isSome_none, bind_map_left]
  rfl

/-- The signature of an ordinary callee depends on its arguments only by the
places that its pointers may point to, once the values in brackets fit. -/
theorem literalResult_ordinary (prog : Program) {f : Name} (sig : Signature) (args : List Expr)
    (ordinary : OrdinaryCallee f) : literalResult prog f sig args = (do
      checkOptions prog f args
      settledSig prog sig none args) := by
  have written : ∀ g t, libraryFunction? f = some (g, t) → (g == reprWriter) = false := by
    intro g t e
    simpa [e] using ordinary.writer
  unfold literalResult
  simp only [checkTextPosition, checkTextWriters, ordinary.string, ordinary.notLiteral, ordinary.lacks]
  cases e : libraryFunction? f with
  | none => simp
  | some p =>
    cases sig.params with
    | nil => simp
    | cons => simp [written p.1 p.2 e]

/-- A signature without pointers is the same for all arguments. -/
theorem settledSig_plain (prog : Program) {sig : Signature} (self : Option Place) (args : List Expr)
    (result : holdsPointer sig.result = false) (params : ∀ p ∈ sig.params, holdsPointer p.ty = false) :
    settledSig prog sig self args = pure sig := by
  have none : sig.params.any (holdsPointer ·.ty) = false := by
    simpa [List.any_eq_false] using params
  unfold settledSig
  simp only [Signature.settled, result, none, Bool.or_self, Bool.not_false, ite_true]
  rfl

/-- The arguments of an ordinary callee have no turns to check first. -/
theorem misfitsInTurn_ordinary {f : Name} (params : List Param) (checks : List (Param → CheckM Unit))
    (ordinary : OrdinaryCallee f) : misfitsInTurn f params checks = pure () := by
  simp only [misfitsInTurn, ordinary.unturned, List.isEmpty_nil, Bool.true_or, ite_true]
  rfl

/-- A callee with no signature that is neither `len` nor `print` is
rejected. -/
theorem builtinCall_ordinary (prog : Program) {f : Name} (args : List Expr) (err : CheckError)
    (typing owning : CheckM Unit) (printing : CheckM (List Nat))
    (check : List Param → CheckM (List (List Place × Nat)))
    (indices : Below Place Unit args) (typeArg expr : Below Expr Ty args) (ordinary : OrdinaryCallee f) :
    builtinCall prog f args err typing owning printing check indices typeArg expr = (match err with
      | .arityMismatch .. | .unexpectedKeyword .. | .missingMethod .. | .noMatchingInit .. | .ambiguousCall .. | .badUnpack
      | .invalidType .. => rejectAfter typing err
      | .unknownVariable _ =>
        if lacksBrackets prog f args.length then rejectAfter typing (.noMatchingInit .unknown) else throw err
      | _ => throw err) := by
  have other := ordinary.standard
  have text := ordinary.text
  have chain : f ≠ "$chainmisfit" := by simpa [chainMisfit] using ordinary.chain
  simp only [standardCall, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_false_iff_not,
    not_or] at other
  have ranges : f ≠ "$rangeMore" ∧ f ≠ "$rangeNext" := by simp_all [rangeMore, rangeNext]
  -- `split` and `simp` on this match run out of time. Each step decides its next test of
  -- the name, which unification finds only when it may unfold the match.
  unfold builtinCall
  set_option smartUnfolding false in
  repeat refine (dite_eq_right (by first
    | exact chain | exact ranges.1 | exact ranges.2 | simp only [other, not_false_eq_true])).trans ?_
  cases err <;> first
    | rfl
    | simp only [rejectStringMethod, text]

/-- A call of an ordinary callee resolves it (`resolveCallee`), types its
arguments before its first, a place, requires the receiver of an in-place
method mutable, rejects a variable that hides its callee, then checks its
arguments against its signature and finishes, or reports what the callee
without one is (`missingCall`). -/
theorem checkExprAs_call (prog : Program) (asRef : Bool) {f : Name} (args : List Expr) (late : Bool)
    (target : Option Place) (arg : Bool) (ordinary : OrdinaryCallee f) :
    checkExprAs prog asRef (.call f args) late target arg = (do
      if let .place p :: rest := args then
        resolveCallee prog f (typePlace prog p)
        typeFirst prog f (typePlace prog p) (rest.attach.map fun ⟨a, _⟩ => (a, typeArg prog a))
      else resolveCallee prog f
      requireInPlace f args
      rejectCalledVar prog f (typeArgs prog args)
      match callSig prog f with
      | .ok declared =>
        checkOptions prog f args
        let sig ← settledSig prog declared none args
        let fit := if (findStruct prog f).isSome then Fit.init (.struct f) else boundFit prog f sig.params .call
        let locs ← (do pure ((← sharedLocs prog f declared none args) ++ (← locationArgs prog sig.params args)))
        callOrder (ownArgs prog args) (arityMisfit fit f sig.params.length args.length) (callLocations f sig.params locs)
          (checkArgs prog fit f .call sig.params args sig.params.length args.length)
          (finishCall prog asRef false f sig args)
      | .error err => missingCall prog f args err) := by
  rw [checkExprAs.eq_def]
  simp only [literalResult_ordinary prog _ _ ordinary, misfitsInTurn_ordinary _ _ ordinary, pure_bind, bind_assoc,
    checkInvocation_ordinary prog _ _ _ _ _ _ ordinary, builtinCall_ordinary prog _ _ _ _ _ _ _ _ _ ordinary,
    fun sig => finishCall_late prog asRef late sig args ordinary]
  have other := ordinary.standard
  simp only [standardCall, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_false_iff_not,
    not_or] at other
  have noWriter : writesText f = false := by
    simp only [writesText, stringWrite, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_false_iff_not, not_or]
    exact ⟨by simp_all [stringCallee], by simp_all, by simp_all, by simp_all, by simp_all, by simp_all⟩
  have notString : (f == "String") = false := beq_eq_false_iff_ne.mpr other.1
  simp only [notString, id]
  by_cases len : f = "len"
  · subst len
    rcases args with _ | ⟨e, _ | ⟨e', rest⟩⟩
    all_goals try cases e
    all_goals
      dsimp only
      repeat refine congrArg (bind _) (funext fun _ => ?_)
      cases callSig prog "len" with
      | ok sig => rfl
      | error err => cases err <;> rfl
  by_cases print : f = "print"
  · subst print
    rcases args with _ | ⟨e, rest⟩
    all_goals try cases e
    all_goals
      dsimp only
      repeat refine congrArg (bind _) (funext fun _ => ?_)
      cases callSig prog "print" with
      | ok sig => rfl
      | error err => cases err <;> first | rfl | exact (bind_pure _).symm | exact bind_pure _
  have missing (err : CheckError) : missingCall prog f args err = (match err with
      | .arityMismatch .. | .unexpectedKeyword .. | .missingMethod .. | .noMatchingInit .. | .ambiguousCall .. | .badUnpack
      | .invalidType .. => rejectAfter (typeArgs prog args) err
      | .unknownVariable _ =>
        if lacksBrackets prog f args.length then rejectAfter (typeArgs prog args) (.noMatchingInit .unknown) else throw err
      | _ => throw err) := by
    cases err <;> simp [missingCall, len]
  simp only [missing]
  rcases args with _ | ⟨e, rest⟩
  all_goals try cases e
  all_goals
    dsimp only
    repeat refine congrArg (bind _) (funext fun _ => ?_)
    cases callSig prog f with
    | ok sig => rfl
    | error err =>
      dsimp only
      split
      case h_1 => exact absurd rfl len
      case h_2 => exact absurd rfl len
      case h_3 => exact absurd rfl print
      case h_4 => exact absurd ordinary.standard (by decide +kernel)
      case h_5 => rw [noWriter]; rfl
      case h_6 => rfl

/-- The same for a callee whose parameters have no origins of their own. -/
theorem checkExprAs_plainCall (prog : Program) (asRef : Bool) {f : Name} (args : List Expr) (late : Bool)
    (target : Option Place) (arg : Bool) (ordinary : OrdinaryCallee f) (unbound : refOrigins prog f = []) :
    checkExprAs prog asRef (.call f args) late target arg = (do
      if let .place p :: rest := args then
        resolveCallee prog f (typePlace prog p)
        typeFirst prog f (typePlace prog p) (rest.attach.map fun ⟨a, _⟩ => (a, typeArg prog a))
      else resolveCallee prog f
      requireInPlace f args
      rejectCalledVar prog f (typeArgs prog args)
      match callSig prog f with
      | .ok declared =>
        checkOptions prog f args
        let sig ← settledSig prog declared none args
        let fit := if (findStruct prog f).isSome then Fit.init (.struct f) else .call
        let locs ← locationArgs prog sig.params args
        callOrder (ownArgs prog args) (arityMisfit fit f sig.params.length args.length) (callLocations f sig.params locs)
          (checkArgs prog fit f .call sig.params args sig.params.length args.length)
          (finishCall prog asRef false f sig args)
      | .error err => missingCall prog f args err) := by
  rw [checkExprAs_call prog asRef args late target arg ordinary]
  simp only [boundFit_plain unbound, sharedLocs_plain ((originKey_other ordinary.noMethod).symm ▸ unbound), pure_bind, List.nil_append, bind_pure]

end MojoGrimoire.Check
