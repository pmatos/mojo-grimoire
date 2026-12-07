import MojoGrimoire.Soundness.ScalarCheck
import MojoGrimoire.Soundness.ScalarCheckOperand
import MojoGrimoire.Soundness.ScalarTyping
import MojoGrimoire.Soundness.ScalarMutCheck

/-!
Validating one argument of a call to a function with scalar parameters,
in a program of scalar functions. A scalar argument of a `read` or `var`
parameter is passed by value; one of a `mut` parameter must be a
variable. Checking an argument reads the state, and types it at its
parameter's type. A variable is read once every argument is checked, and
so is checked again then; the changes that other arguments record
invalidate no whole variable.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

namespace ScalarCheck

/-- Comparing an argument's type with its parameter's reads the state,
and succeeds only when they are the same. -/
theorem expectSame {s : Check.State} (fit : Fit) (target t : Ty) :
    CheckReads (expectArg fit target t) s (fun _ => t = target) := by
  unfold expectArg
  by_cases h : target = t
  · subst h
    simp only [beq_self_eq_true]
    exact CheckReads.pure _ trivial
  · have ne : (target == t) = false := by simpa using h
    simp only [ne]
    exact CheckReads.fail _

/-- How many changes the state records reads it. -/
theorem markReads (s : Check.State) : CheckReads mark s (fun _ => True) :=
  CheckReads.bind (CheckReads.get s) (fun _ _ => CheckReads.pure _ trivial)

/-- Checking a variable by reference is reading its place. -/
theorem scalarCheckVariableRead (prog : Program) (x : Name) :
    checkExprAs prog true (.place (.var x)) = readPlace prog (.var x) := by
  rw [checkExprAs, indicesOf_var, pure_bind]
  rfl

/-- Checking a variable by value is copying its place. -/
theorem scalarCheckVariableCopy (prog : Program) (x : Name) :
    checkExprAs prog false (.place (.var x)) = copyPlace prog (.var x) := by
  rw [checkExprAs, indicesOf_var, pure_bind]
  rfl

/-- In a program of scalar functions, a call has no location of its own:
it reads no getter late and returns no reference. -/
theorem locOfAs_call {prog : Program} (fragment : ScalarFunctions prog) {f : Name}
    (free : structFree prog f = true) (args : List Expr) (st : Bool) (mutableOf : Place → CheckM Bool) :
    (do pure (((← locOfAs prog st (.call f args) mutableOf).map (·.1)).getD []) :
      CheckM (List Place)) = pure [] := by
  simp only [locOfAs]
  cases h : callSig prog f with
  | error =>
    funext s
    simp only [findVar, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.pure, Except.bind]
    cases (List.find? (fun x => x.name == f) s.vars).isSome <;> rfl
  | ok sig =>
    obtain ⟨fd, callee, rfl⟩ := fragment.signature free h
    funext s
    simp only [findVar, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.pure, Except.bind, funSig, callee.origin]
    cases (List.find? (fun x => x.name == f) s.vars).isSome <;> rfl

/-- In a program of scalar functions, a call has no place for a later
operand to change before it is read. -/
theorem lateLocs_call {prog : Program} (fragment : ScalarFunctions prog) {f : Name}
    (free : structFree prog f = true) (args : List Expr) : lateLocs prog (.call f args) = pure [] := by
  simp only [lateLocs, lateGetter_free free, Bool.false_eq_true, ite_false, locsOf, locOf]
  funext s
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get]
  exact congrFun (locOfAs_call fragment free args s.strictOrigins passedMutable) s

/-- The only late location of a scalar expression is its top-level variable. -/
def scalarPlaces : Expr → List Place
  | .place p => [p]
  | _ => []

/-- A scalar expression is read late only from its top-level variable. -/
theorem scalarLateLocs {prog : Program} (fragment : ScalarFunctions prog) {e : Expr}
    (free : callsFree prog e = true) (scalar : scalarExpr e = true) :
    lateLocs prog e = pure (scalarPlaces e) := by
  cases e <;> first | rfl | (solve | cases scalar) |
    (simp only [lateLocs, locsOf, locOf, locOfAs, scalarPlaces]; rfl) | skip
  exact lateLocs_call fragment (callsFree_call free).1 _

/-- Checking again the place a scalar operand is read from reads the state. -/
theorem recheckOne {prog : Program} {s : Check.State} {e : Expr} (k : Nat)
    (scalar : scalarExpr e = true) (locals : ∀ v ∈ s.vars, ScalarAccess v.access)
    (value : CheckReads (checkExprAs prog true e) s (ScalarTypedAs prog (Strict s) s.vars e)) :
    CheckReads ((scalarPlaces e).forM fun p => do
      let _ ← readPlace prog p
      requireUnchanged prog p k) s (fun _ => True) := by
  cases e using scalarExpr_induct with
  | case1 | case2 | case4 | case5 | case6 => exact CheckReads.pure _ trivial
  | case3 x =>
    rw [scalarCheckVariableRead] at value
    simp only [scalarPlaces, List.forM_eq_forM, List.forM_cons, List.forM_nil, bind_assoc]
    apply CheckReads.bind value
    intro _ _
    apply CheckReads.bind (unchangedVar prog s x k locals)
    intro _ _; exact CheckReads.pure _ trivial
  | case7 _ other => simp [other] at scalar

/-- A scalar operand is no literal read late. -/
theorem scalarLiteralLocs {e : Expr} (he : scalarExpr e = true) (prog : Program) :
    literalLocs prog e = pure [] := by cases e <;> first | rfl | cases he

/-- Checking an operand as a value of the type `t`, with the retry after
an implicit copy, reads the state and types the operand at `t` when its
first check does: the retry never succeeds. -/
theorem resultCopyRetry {prog : Program} {s : Check.State} {e : Expr} (fit : Fit) (t : Ty)
    (check : Bool → CheckM Ty) (retry : CheckM Bool)
    (first : CheckReads (check false) s (ScalarTypedAs prog (Strict s) s.vars e)) :
    CheckReads (resultCopyLast e fit t check retry) s
      (fun _ => ScalarTypedAs prog (Strict s) s.vars e t) := by
  unfold resultCopyLast
  apply CheckReads.bind (P := ScalarTypedAs prog (Strict s) s.vars e)
  · apply CheckReads.catchAll first
    intro err
    dsimp only
    repeat' first | exact CheckReads.fail _ | (apply CheckReads.afterAny; intro _ _) | split
  · intro u typed
    exact (expectSame fit t u).weaken fun _ ht => ht ▸ typed

/-- Reading a scalar variable, by reference or by value, reads the state
and gives its type, and its initialization where the checker validates
ownership. -/
theorem variableUse {prog : Program} {s : Check.State} {x : Name} (mode : ScalarMode s)
    (locals : ∀ v ∈ s.vars, ScalarAccess v.access ∧ (v.ty = .int ∨ v.ty = .bool)) (asRef : Bool) :
    CheckReads (checkExprAs prog asRef (.place (.var x))) s
      (ScalarTypedAs prog (Strict s) s.vars (.place (.var x))) := by
  intro c t s' ok
  cases found : s.vars.find? (·.name == x) with
  | none => rw [unknownVariable (s := {s with changes := c}) found] at ok; contradiction
  | some v =>
    obtain ⟨access, scalar⟩ := locals v (List.mem_of_find?_eq_some found)
    obtain ⟨rfl, rfl, init⟩ := checkedVariableAs (s := {s with changes := c}) (mode.changes c) found access scalar ok
    exact ⟨rfl, .var found scalar init⟩

/-- A scalar argument that is no place cannot be passed to a `mut`
parameter: the check rejects it. -/
theorem notPlaceMut {prog : Program} {s : Check.State} {b : Expr} {prm : Param}
    (fragment : ScalarFunctions prog) (free : callsFree prog b = true) (scalar : scalarExpr b = true)
    (param : scalarParam prm = true) (isMut : prm.conv = .mutable) (notPlace : ∀ p, b ≠ .place p) (fit : Fit) (callee : Name)
    (load : ArgLoad) :
    CheckReads (checkArg prog fit callee prm load b) s (fun _ => False) := by
  have located : CheckReads (locOf prog b) s (fun r => r = none ∨ r = some ([], false)) := by
    unfold locOf
    exact ScalarCheck.scalarLocOfGet fragment free scalar notPlace _
  have byValue := passedByValue_scalar (prog := prog) param
  rw [isMut] at byValue
  cases b <;> first | exact absurd rfl (notPlace _) | (solve | cases scalar) | skip
  all_goals
    rw [checkArg.eq_def]
    dsimp only
    unfold passExprArg
    simp only [isMut, byValue, Bool.false_and, Bool.false_eq_true, ite_false, Bool.not_true,
      beq_self_eq_true]
    apply CheckReads.bind located
    rintro _ (rfl | rfl)
    · exact CheckReads.afterAny fun _ _ => CheckReads.fail _
    · exact CheckReads.afterAny fun _ _ => CheckReads.afterAny fun _ _ => by
        simp only [Bool.not_false, Bool.and_true, ite_true]
        exact CheckReads.bind (CheckReads.fail (post := fun _ => False) _) fun _ f => f.elim

/-- Checking a scalar argument passed to a scalar parameter reads the
state, types the argument at the parameter's type, and gives the places
it is read from once every argument is evaluated. The argument of a `mut`
parameter is a variable. -/
theorem scalarArgument {prog : Program} {s : Check.State} {b : Expr} {prm : Param}
    (fragment : ScalarFunctions prog) (free : callsFree prog b = true) (scalar : scalarExpr b = true)
    (param : scalarParam prm = true) (fit : Fit) (callee : Name) (load : ArgLoad)
    (value : ∀ ref, CheckReads (checkExprAs prog ref b) s (ScalarTypedAs prog (Strict s) s.vars b)) :
    CheckReads (checkArg prog fit callee prm load b) s
      (fun l => ScalarTypedAs prog (Strict s) s.vars b prm.ty ∧ l.1 = scalarPlaces b ∧
        (prm.conv = .mutable → ∃ x, b = .place (.var x))) := by
  obtain ⟨conv, _⟩ := scalarParam_parts param
  by_cases isMut : prm.conv = .mutable
  · cases b using scalarExpr_induct with
    | case3 x =>
      rw [checkArg]
      simp only [indicesOf_var, pure_bind, passPlace, isMut]
      rw [rejectIntElem_var, pure_bind, bind_assoc]
      have read := value true
      rw [scalarCheckVariableRead] at read
      apply CheckReads.bind read
      intro t typed
      rw [bind_assoc]
      apply CheckReads.bind (expectSame fit prm.ty t)
      rintro _ rfl
      apply CheckReads.bind (requireMutableReads _ fit s)
      intro _ _
      apply CheckReads.bind (markReads s)
      intro k _
      exact CheckReads.pure _ ⟨typed, rfl, fun _ => ⟨x, rfl⟩⟩
    | case7 _ other => simp [other] at scalar
    | _ =>
      have never := notPlaceMut (s := s) fragment free scalar param isMut (by simp) fit callee load
      exact never.weaken fun _ f => f.elim
  have byValue : passedByValue prog prm = true := passedByValue_byValue param isMut
  have conv : prm.conv = .read ∨ prm.conv = .owned := by
    rcases conv with h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd h isMut
  have takeValue (arg : checkArg prog fit callee prm load b = do
        resultCopyLast b fit prm.ty (checkExprAs prog · b) (returnsRef prog b)
        let k ← mark
        pure (← lateLocs prog b, k)) :
      CheckReads (checkArg prog fit callee prm load b) s
        (fun l => ScalarTypedAs prog (Strict s) s.vars b prm.ty ∧
          l.1 = scalarPlaces b ∧ (prm.conv = .mutable → ∃ x, b = .place (.var x))) := by
    rw [arg]
    apply CheckReads.bind (resultCopyRetry fit prm.ty (checkExprAs prog · b) _ (value false))
    intro _ typed
    apply CheckReads.bind (markReads s)
    intro k _
    rw [scalarLateLocs fragment free scalar, pure_bind]
    exact CheckReads.pure _ ⟨typed, rfl, fun h => absurd h isMut⟩
  have notOut : (prm.conv == .out || prm.conv == .deinit) = false := by
    rcases conv with h | h <;> simp [h]
  have notMut : (prm.conv == .mutable) = false := by
    rcases conv with h | h <;> simp [h]
  cases b using scalarExpr_induct with
  | case1 | case2 | case4 | case5 | case6 =>
    apply takeValue
    rw [checkArg.eq_def]
    simp only [passExprArg, byValue, notOut, notMut, ite_true, ite_false, Bool.false_eq_true,
      pure_bind, scalarExprModes free scalar]
    rfl
  | case3 x =>
    rw [checkArg]
    simp only [indicesOf_var, pure_bind, passPlace]
    rcases conv with h | h
    · simp only [h]
      rw [show rejectIntElemArg prog Conv.read (.var x) (pure ()) = pure () from rfl, pure_bind,
        bind_assoc]
      have read := value true
      rw [scalarCheckVariableRead] at read
      apply CheckReads.bind read
      intro t typed
      apply CheckReads.bind (expectSame fit prm.ty t)
      rintro _ rfl
      apply CheckReads.bind (markReads s)
      intro k _
      exact CheckReads.pure _ ⟨typed, rfl, fun h' => nomatch h'⟩
    · simp only [h]
      rw [show rejectIntElemArg prog Conv.owned (.var x) (pure ()) = pure () from rfl, pure_bind,
        bind_assoc]
      have read := value false
      rw [scalarCheckVariableCopy] at read
      apply CheckReads.bind read
      intro t typed
      apply CheckReads.bind (expectSame fit prm.ty t)
      rintro _ rfl
      apply CheckReads.bind (markReads s)
      intro k _
      exact CheckReads.pure _ ⟨typed, rfl, fun h' => nomatch h'⟩
  | case7 _ other => simp [other] at scalar

/-- Checking the scalar arguments of a call against scalar parameters, in
order, reads the state, finds one argument for each parameter, types each
at its parameter's type, and gives the places each is read from. -/
theorem scalarArguments {prog : Program} {s : Check.State} (fragment : ScalarFunctions prog)
    (fit : Fit) (callee : Name) (load : ArgLoad) (n m : Nat) :
    ∀ (params : List Param) (args : List Expr), (∀ prm ∈ params, scalarParam prm = true) →
      (∀ a ∈ args, scalarExpr a = true) → (∀ a ∈ args, callsFree prog a = true) →
      (∀ a ∈ args, ∀ ref, CheckReads (checkExprAs prog ref a) s (ScalarTypedAs prog (Strict s) s.vars a)) →
      CheckReads (checkArgs prog fit callee load params args n m) s (fun ls =>
        args.length = params.length ∧
        (∀ a prm, (a, prm) ∈ args.zip params → ScalarTypedAs prog (Strict s) s.vars a prm.ty) ∧
        ls.map Prod.fst = args.map scalarPlaces ∧
        (∀ a prm, (a, prm) ∈ args.zip params → prm.conv = .mutable → ∃ x, a = .place (.var x)))
  | [], [], _, _, _, _ => by
    rw [checkArgs]
    exact CheckReads.pure _ ⟨rfl, by simp, rfl, by simp⟩
  | [], _ :: _, _, _, _, _ | _ :: _, [], _, _, _, _ => by
    rw [checkArgs] <;> first | exact CheckReads.fail _ | (intros; simp_all)
  | prm :: prms, a :: rest, params, scalar, free, value => by
    rw [checkArgs]
    apply CheckReads.bind (scalarArgument fragment (free a (.head _)) (scalar a (.head _)) (params prm (.head _)) fit
      callee load (value a (.head _)))
    rintro l ⟨typed, hl, place⟩
    apply CheckReads.bind (scalarArguments fragment fit callee load n m prms rest
      (fun q mem => params q (.tail _ mem)) (fun b mem => scalar b (.tail _ mem))
      (fun b mem => free b (.tail _ mem)) (fun b mem => value b (.tail _ mem)))
    rintro ls ⟨length, typedRest, hls, placesRest⟩
    refine CheckReads.pure _ ⟨by simp [length], fun b q mem => ?_, by simp [hl, hls], fun b q mem => ?_⟩
    · simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
      rcases mem with ⟨rfl, rfl⟩ | mem
      · exact typed
      · exact typedRest b q mem
    · simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
      rcases mem with ⟨rfl, rfl⟩ | mem
      · exact place
      · exact placesRest b q mem

end ScalarCheck

end MojoGrimoire.Soundness
